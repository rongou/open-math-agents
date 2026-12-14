import OMAReductions.R_oeis_a015134_R1
import Mathlib

-- Step oeis-a015134.R1.H1: hypothesis H1 of reduction oeis-a015134.R1 (proved)
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.AuxStep

open Function Finset Matrix
open scoped BigOperators

abbrev V (n : ℕ) := Fin 2 → ZMod n

def A (R : Type*) [Ring R] : Matrix (Fin 2) (Fin 2) R := !![0, 1; 1, 1]

def F (n : ℕ) (v : V n) : V n := A (ZMod n) *ᵥ v

theorem F_coord (n : ℕ) (v : V n) :
    F n v 0 = v 1 ∧ F n v 1 = v 0 + v 1 := by
  simp [F, A, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem F_inj (n : ℕ) : Injective (F n) := by
  intro x y h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  rw [(F_coord _ _).1, (F_coord _ _).1] at h0
  rw [(F_coord _ _).2, (F_coord _ _).2, h0] at h1
  funext i
  fin_cases i
  · exact add_right_cancel h1
  · exact h0

theorem F_iter (n k : ℕ) (v : V n) : (F n)^[k] v = (A (ZMod n) ^ k) *ᵥ v := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iterate_succ_apply', ih, pow_succ', F, Matrix.mulVec_mulVec]

def enc (n : ℕ) (v : V n) : ℕ × ℕ := ((v 0).val, (v 1).val)

theorem enc_inj (n : ℕ) [NeZero n] : Injective (enc n) := by
  intro x y h
  funext i
  fin_cases i
  · exact ZMod.val_injective _ (congrArg Prod.fst h)
  · exact ZMod.val_injective _ (congrArg Prod.snd h)

theorem enc_semiconj (n : ℕ) [NeZero n] :
    Semiconj (enc n) (F n) (OMA.S_oeis_a015134.step n) := by
  intro v
  simp [enc, OMA.S_oeis_a015134.step, (F_coord _ _).1, (F_coord _ _).2, ZMod.val_add]

theorem enc_univ (n : ℕ) [NeZero n] :
    univ.image (enc n) = range n ×ˢ range n := by
  classical
  ext x
  simp only [mem_image, mem_univ, true_and, mem_product, mem_range]
  constructor
  · rintro ⟨v, rfl⟩
    exact ⟨ZMod.val_lt _, ZMod.val_lt _⟩
  · intro hx
    refine ⟨![((x.1 : ℕ) : ZMod n), ((x.2 : ℕ) : ZMod n)], ?_⟩
    ext <;> simp [enc, ZMod.val_natCast, Nat.mod_eq_of_lt, hx.1, hx.2]

noncomputable def cyc {α : Type*} [Fintype α] [DecidableEq α] (f : α → α) (x : α) : Finset α :=
  (range (minimalPeriod f x)).image (fun k => f^[k] x)

theorem mem_cyc {α : Type*} [Fintype α] [DecidableEq α] {f : α → α} (hf : Injective f) (x y : α) :
    y ∈ cyc f x ↔ ∃ k, f^[k] x = y := by
  constructor
  · intro h
    obtain ⟨k, _, hk⟩ := mem_image.mp h
    exact ⟨k, hk⟩
  · rintro ⟨k, rfl⟩
    exact mem_image.mpr ⟨k % minimalPeriod f x,
      mem_range.mpr (Nat.mod_lt _ (minimalPeriod_pos_of_mem_periodicPts (hf.mem_periodicPts x))),
      iterate_mod_minimalPeriod_eq⟩

theorem card_cyc {α : Type*} [Fintype α] [DecidableEq α] (f : α → α) (x : α) :
    (cyc f x).card = minimalPeriod f x := by
  unfold cyc
  rw [card_image_of_injOn, card_range]
  intro i hi j hj h
  exact (iterate_eq_iterate_iff_of_lt_minimalPeriod (mem_range.mp hi) (mem_range.mp hj)).mp h

theorem cyc_eq_iff {α : Type*} [Fintype α] [DecidableEq α] {f : α → α} (hf : Injective f) (x y : α) :
    cyc f x = cyc f y ↔ y ∈ cyc f x := by
  constructor
  · intro h
    rw [h, mem_cyc hf]
    exact ⟨0, rfl⟩
  · intro h
    obtain ⟨k, hk⟩ := (mem_cyc hf x y).mp h
    have hr : f^[minimalPeriod f x - k % minimalPeriod f x] y = x := by
      rw [← hk, ← iterate_mod_minimalPeriod_eq (n := k) (x := x), ← iterate_add_apply,
        Nat.sub_add_cancel (Nat.mod_lt _ (minimalPeriod_pos_of_mem_periodicPts (hf.mem_periodicPts x))).le]
      exact iterate_minimalPeriod
    ext z
    simp only [mem_cyc hf]
    constructor
    · rintro ⟨j, hj⟩
      exact ⟨j + (minimalPeriod f x - k % minimalPeriod f x), by rw [iterate_add_apply, hr, hj]⟩
    · rintro ⟨j, hj⟩
      exact ⟨j + k, by rw [iterate_add_apply, hk, hj]⟩

theorem sum_cyc {α : Type*} [Fintype α] [DecidableEq α] {f : α → α} (hf : Injective f) :
    ((univ.image (cyc f)).card : ℚ) = ∑ x : α, (1 : ℚ) / minimalPeriod f x := by
  classical
  rw [← sum_fiberwise_of_maps_to (g := cyc f) (t := univ.image (cyc f))
    (fun i hi => mem_image_of_mem _ hi) (fun x => (1 : ℚ) / minimalPeriod f x)]
  calc
    _ = ∑ _y ∈ univ.image (cyc f), (1 : ℚ) := by simp
    _ = _ := by
      apply sum_congr rfl
      intro s hs
      obtain ⟨x, _, rfl⟩ := mem_image.mp hs
      have he : univ.filter (fun i => cyc f i = cyc f x) = cyc f x := by
        ext i
        simp [eq_comm, cyc_eq_iff hf x i]
      rw [he]
      have hc : ∀ i ∈ cyc f x, minimalPeriod f i = minimalPeriod f x := by
        intro i hi
        obtain ⟨k, rfl⟩ := (mem_cyc hf x i).mp hi
        exact minimalPeriod_apply_iterate (hf.mem_periodicPts x) k
      rw [sum_congr rfl (fun i hi => by rw [hc i hi]), sum_const, card_cyc, nsmul_eq_mul]
      have hp : (minimalPeriod f x : ℚ) ≠ 0 := by
        exact_mod_cast (minimalPeriod_pos_of_mem_periodicPts (hf.mem_periodicPts x)).ne'
      field_simp

theorem orbit_enc (n : ℕ) [NeZero n] (v : V n) :
    OMA.S_oeis_a015134.orbit n (enc n v) = (cyc (F n) v).image (enc n) := by
  classical
  unfold OMA.S_oeis_a015134.orbit
  ext x
  simp only [mem_image, mem_range]
  constructor
  · rintro ⟨k, _, rfl⟩
    refine ⟨(F n)^[k] v, (mem_cyc (F_inj n) _ _).mpr ⟨k, rfl⟩, ?_⟩
    exact enc_semiconj n |>.iterate_right k |>.eq v
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hw
    refine ⟨k, (mem_range.mp hk).trans_le ?_, ?_⟩
    · simpa [V, Fintype.card_fun, ZMod.card, pow_two] using
        (minimalPeriod_le_card (f := F n) (x := v))
    · exact (enc_semiconj n |>.iterate_right k |>.eq v).symm

theorem a_sum (n : ℕ) [NeZero n] :
    (OMA.S_oeis_a015134.a n : ℚ) = ∑ v : V n, (1 : ℚ) / minimalPeriod (F n) v := by
  classical
  rw [← sum_cyc (F_inj n)]
  unfold OMA.S_oeis_a015134.a
  rw [← enc_univ n, image_image]
  have heq : OMA.S_oeis_a015134.orbit n ∘ enc n = (fun s : Finset (V n) => s.image (enc n)) ∘ cyc (F n) := by
    funext v
    exact orbit_enc n v
  rw [heq, ← image_image, card_image_of_injective _]
  intro s t h
  ext v
  have he (s : Finset (V n)) : enc n v ∈ s.image (enc n) ↔ v ∈ s := by
    simp only [mem_image]
    exact ⟨fun ⟨w, hw, hwv⟩ => (enc_inj n hwv) ▸ hw, fun hv => ⟨v, hv, rfl⟩⟩
  change s.image (enc n) = t.image (enc n) at h
  rw [← he s, ← he t, h]


abbrev M := Matrix (Fin 2) (Fin 2) ℤ

theorem lift2 (r : ℤ) (B : M) :
    ∃ C : M, (1 + (4*r) • B)^2 = 1 + (8*r) • ((1+(2:ℤ) • C)*B) := by
  refine ⟨r • B, ?_⟩
  rw [show ∀ X : M, (1+X)^2 = 1 + (2:ℤ) • X + X^2 by
    intro X
    simp [zsmul_eq_mul]
    noncomm_ring]
  simp only [smul_pow, add_mul, one_mul, smul_mul_assoc, smul_add, smul_smul, ← pow_two]
  module

theorem lift3 (r : ℤ) (B : M) :
    ∃ C : M, (1 + (3*r) • B)^3 = 1 + (9*r) • ((1+(3:ℤ) • C)*B) := by
  refine ⟨r • B + r^2 • B^2, ?_⟩
  rw [show ∀ X : M, (1+X)^3 = 1 + (3:ℤ) • X + (3:ℤ) • X^2 + X^3 by
    intro X
    simp [zsmul_eq_mul]
    noncomm_ring]
  simp only [smul_pow, add_mul, one_mul, smul_mul_assoc, smul_add, smul_smul, ← pow_two, ← pow_succ]
  module

theorem lift5 (r : ℤ) (B : M) :
    ∃ C : M, (1 + (5*r) • B)^5 = 1 + (25*r) • ((1+(5:ℤ) • C)*B) := by
  refine ⟨(2 * r) • B + (10 * r^2) • B^2 + (25 * r^3) • B^3 + (25 * r^4) • B^4, ?_⟩
  rw [show ∀ X : M, (1+X)^5 = 1 + (5:ℤ) • X + (10:ℤ) • X^2 + (10:ℤ) • X^3 + (5:ℤ) • X^4 + X^5 by
    intro X
    simp [zsmul_eq_mul]
    noncomm_ring]
  simp only [smul_pow, add_mul, one_mul, smul_mul_assoc, smul_add, smul_smul, ← pow_two, ← pow_succ]
  module

theorem lift7 (r : ℤ) (B : M) :
    ∃ C : M, (1 + (7*r) • B)^7 = 1 + (49*r) • ((1+(7:ℤ) • C)*B) := by
  refine ⟨(3 * r) • B + (35 * r^2) • B^2 + (245 * r^3) • B^3 + (1029 * r^4) • B^4 + (2401 * r^5) • B^5 + (2401 * r^6) • B^6, ?_⟩
  rw [show ∀ X : M, (1+X)^7 = 1 + (7:ℤ) • X + (21:ℤ) • X^2 + (35:ℤ) • X^3 + (35:ℤ) • X^4 + (21:ℤ) • X^5 + (7:ℤ) • X^6 + X^7 by
    intro X
    simp [zsmul_eq_mul]
    noncomm_ring]
  simp only [smul_pow, add_mul, one_mul, smul_mul_assoc, smul_add, smul_smul, ← pow_two, ← pow_succ]
  module


def good (p : ℕ) : Prop := p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7

theorem good_prime {p : ℕ} (hp : good p) : p.Prime := by
  rcases hp with rfl | rfl | rfl | rfl <;> decide

def D (p : ℕ) : ℕ := if p = 2 then 6 else if p = 3 then 8 else if p = 5 then 20 else 16

def R (p : ℕ) : ℕ := if p = 2 then 2 else 1

def B (p : ℕ) : M :=
  if p = 2 then !![1,2;2,3] else if p = 3 then !![4,7;7,11] else
  if p = 5 then !![836,1353;1353,2189] else !![87,141;141,228]

theorem base_eq {p : ℕ} (hp : good p) :
    A ℤ ^ D p = 1 + (p : ℤ)^R p • B p := by
  rcases hp with rfl | rfl | rfl | rfl <;> decide

theorem lift_general {p : ℕ} (hp : good p) (k : ℕ) (b : M) :
    ∃ c : M, (1 + ((p : ℤ)^R p * (p : ℤ)^k) • b)^p =
      1 + ((p : ℤ)^R p * (p : ℤ)^(k+1)) • ((1+(p:ℤ) • c)*b) := by
  rcases hp with rfl | rfl | rfl | rfl
  · change ∃ c : M, (1 + ((2:ℤ)^2 * (2:ℤ)^k) • b)^2 =
        1 + ((2:ℤ)^2 * (2:ℤ)^(k+1)) • ((1+(2:ℤ) • c)*b)
    rw [show (2:ℤ)^2 = 4 by decide,
      show (4:ℤ) * (2:ℤ)^(k+1) = 8 * (2:ℤ)^k by rw [pow_succ]; ring]
    exact lift2 ((2:ℤ)^k) b
  · change ∃ c : M, (1 + ((3:ℤ)^1 * (3:ℤ)^k) • b)^3 =
        1 + ((3:ℤ)^1 * (3:ℤ)^(k+1)) • ((1+(3:ℤ) • c)*b)
    rw [show (3:ℤ)^1 = 3 by decide,
      show (3:ℤ) * (3:ℤ)^(k+1) = 9 * (3:ℤ)^k by rw [pow_succ]; ring]
    exact lift3 ((3:ℤ)^k) b
  · change ∃ c : M, (1 + ((5:ℤ)^1 * (5:ℤ)^k) • b)^5 =
        1 + ((5:ℤ)^1 * (5:ℤ)^(k+1)) • ((1+(5:ℤ) • c)*b)
    rw [show (5:ℤ)^1 = 5 by decide,
      show (5:ℤ) * (5:ℤ)^(k+1) = 25 * (5:ℤ)^k by rw [pow_succ]; ring]
    exact lift5 ((5:ℤ)^k) b
  · change ∃ c : M, (1 + ((7:ℤ)^1 * (7:ℤ)^k) • b)^7 =
        1 + ((7:ℤ)^1 * (7:ℤ)^(k+1)) • ((1+(7:ℤ) • c)*b)
    rw [show (7:ℤ)^1 = 7 by decide,
      show (7:ℤ) * (7:ℤ)^(k+1) = 49 * (7:ℤ)^k by rw [pow_succ]; ring]
    exact lift7 ((7:ℤ)^k) b

theorem lifted {p : ℕ} (hp : good p) (k : ℕ) :
    ∃ c : M, A ℤ ^ (D p * p^k) =
      1 + (p : ℤ)^(R p + k) • ((1+(p:ℤ) • c)*B p) := by
  induction k with
  | zero =>
    exact ⟨0, by simpa using base_eq hp⟩
  | succ k ih =>
    obtain ⟨c, hc⟩ := ih
    obtain ⟨c', hc'⟩ := lift_general hp k ((1+(p:ℤ) • c)*B p)
    refine ⟨c'+c+(p:ℤ) • (c'*c), ?_⟩
    have hU : (1+(p:ℤ) • c') * (1+(p:ℤ) • c) =
        1+(p:ℤ) • (c'+c+(p:ℤ) • (c'*c)) := by
      simp only [smul_add, smul_smul, add_mul, one_mul, mul_add, mul_one,
        smul_mul_assoc, mul_smul_comm]
      abel
    rw [pow_succ p k, ← Nat.mul_assoc, pow_mul, hc, pow_add, hc',
      ← Matrix.mul_assoc, hU]
    congr 2
    simp only [pow_add, pow_one]

def red {m n : ℕ} (h : m ∣ n) (v : V n) : V m :=
  fun i => ZMod.castHom h (ZMod m) (v i)

theorem red_semiconj {m n : ℕ} (h : m ∣ n) :
    Semiconj (red h) (F n) (F m) := by
  intro v
  funext i
  fin_cases i
  · change red h (F n v) 0 = F m (red h v) 0
    simp only [red, (F_coord _ _).1]
  · change red h (F n v) 1 = F m (red h v) 1
    simp only [red, (F_coord _ _).2, map_add]

theorem period_red {m n : ℕ} (h : m ∣ n) (v : V n) :
    minimalPeriod (F m) (red h v) ∣ minimalPeriod (F n) v := by
  apply IsPeriodicPt.minimalPeriod_dvd
  change (F m)^[minimalPeriod (F n) v] (red h v) = red h v
  rw [← ((red_semiconj h).iterate_right _).eq, iterate_minimalPeriod]

theorem period_eq_of_semiconj {α β : Type*} {f : α → α} {g : β → β}
    {e : α → β} (he : Injective e) (h : Semiconj e f g) (v : α) :
    minimalPeriod g (e v) = minimalPeriod f v := by
  apply Nat.dvd_antisymm
  · apply IsPeriodicPt.minimalPeriod_dvd
    change g^[minimalPeriod f v] (e v) = e v
    rw [← (h.iterate_right _).eq, iterate_minimalPeriod]
  · apply IsPeriodicPt.minimalPeriod_dvd
    apply he
    rw [(h.iterate_right _).eq, iterate_minimalPeriod]

def intMat (n : ℕ) (b : M) : Matrix (Fin 2) (Fin 2) (ZMod n) :=
  (Int.castRingHom (ZMod n)).mapMatrix b

theorem intMat_A (n : ℕ) : intMat n (A ℤ) = A (ZMod n) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [intMat, A]

theorem intMat_smul (n : ℕ) (z : ℤ) (b : M) :
    intMat n (z • b) = (z : ZMod n) • intMat n b := by
  ext i j
  change (((z • b) i j : ℤ) : ZMod n) = ((z : ZMod n) • intMat n b) i j
  rw [Matrix.smul_apply, Matrix.smul_apply]
  change ((z * b i j : ℤ) : ZMod n) = (z : ZMod n) * (b i j : ZMod n)
  push_cast
  rfl

theorem F_period_iff_intMatrix (n d : ℕ) (v : V n) :
    IsPeriodicPt (F n) d v ↔ intMat n (A ℤ ^ d - 1) *ᵥ v = 0 := by
  change (F n)^[d] v = v ↔ _
  simp only [F_iter, intMat, map_sub, map_one, map_pow, sub_mulVec, one_mulVec, sub_eq_zero]
  change _ ↔ (intMat n (A ℤ)) ^ d *ᵥ v = v
  rw [intMat_A]

theorem smul_mulVec' {S : Type*} [CommRing S] (a : S)
    (b : Matrix (Fin 2) (Fin 2) S) (v : Fin 2 → S) :
    (a • b) *ᵥ v = a • (b *ᵥ v) := by
  ext i
  simp only [mulVec, dotProduct, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc, Pi.smul_apply]

theorem scale_zero_iff {p : ℕ} (hp : p.Prime) (k j : ℕ) (v : V (p^(k+j))) :
    ((p:ZMod (p^(k+j)))^k) • v = 0 ↔
      red (m := p^j) (pow_dvd_pow _ (by omega)) v = 0 := by
  have : NeZero (p^(k+j)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  rw [funext_iff, funext_iff]
  apply forall_congr'
  intro i
  have hv : ((v i).val : ZMod (p^(k+j))) = v i := ZMod.natCast_zmod_val _
  simp only [red, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
  rw [← hv, ← Nat.cast_pow, ← Nat.cast_mul, map_natCast]
  rw [CharP.cast_eq_zero_iff (ZMod (p^(k+j))), CharP.cast_eq_zero_iff (ZMod (p^j))]
  generalize (v i).val = a
  rw [pow_add]
  exact Nat.mul_dvd_mul_iff_left (pow_pos hp.pos _)

theorem red_intMat_mulVec {m n : ℕ} (h : m ∣ n) (b : M) (v : V n) :
    red h (intMat n b *ᵥ v) = intMat m b *ᵥ red h v := by
  ext i
  simp only [red, mulVec, dotProduct, map_sum, map_mul, intMat, RingHom.mapMatrix_apply,
    Matrix.map_apply]
  apply sum_congr rfl
  intro x hx
  change ZMod.castHom h (ZMod m) (b i x : ZMod n) * _ = (b i x : ZMod m) * _
  rw [map_intCast]

theorem unit_factor_cancel {p j : ℕ} (hj : j ≤ 2) (c : M) (v : V (p^j)) :
    intMat (p^j) (1+(p:ℤ) • c) *ᵥ v = 0 ↔ v = 0 := by
  constructor
  · intro h
    have hprod : intMat (p^j) (1-(p:ℤ) • c) * intMat (p^j) (1+(p:ℤ) • c) = 1 := by
      simp only [intMat, ← map_mul]
      have he : (1-(p:ℤ) • c) * (1+(p:ℤ) • c) = 1 - ((p:ℤ)^2) • (c*c) := by
        rw [show ∀ X : M, (1-X)*(1+X)=1-X^2 by intro X; noncomm_ring, smul_pow, pow_two, pow_two]
      rw [he]
      change intMat (p^j) _ = _
      rw [intMat, map_sub, map_one]
      change 1 - intMat (p^j) _ = _
      rw [intMat_smul]
      have hz : (((p:ℤ)^2 : ℤ) : ZMod (p^j)) = 0 := by
        rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
        exact_mod_cast pow_dvd_pow p hj
      rw [hz, zero_smul, sub_zero]
    have hh := congrArg (fun w => intMat (p^j) (1-(p:ℤ) • c) *ᵥ w) h
    rwa [mulVec_mulVec, hprod, one_mulVec, mulVec_zero] at hh
  · rintro rfl
    simp

theorem lifted_period {p : ℕ} (hp : good p) (k j : ℕ) (hj : j ≤ 2)
    (v : V (p^(R p + k + j))) :
    IsPeriodicPt (F _) (D p * p^k) v ↔
    intMat (p^j) (B p) *ᵥ red (m := p^j) (pow_dvd_pow _ (by omega)) v = 0 := by
  obtain ⟨c, hc⟩ := lifted hp k
  rw [F_period_iff_intMatrix, hc, add_sub_cancel_left, intMat_smul, smul_mulVec']
  push_cast
  rw [scale_zero_iff (good_prime hp), red_intMat_mulVec]
  change intMat _ ((1+(p:ℤ) • c)*B p) *ᵥ _ = 0 ↔ _
  rw [show intMat (p^j) ((1+(p:ℤ) • c)*B p) =
    intMat (p^j) (1+(p:ℤ) • c) * intMat (p^j) (B p) from map_mul _ _ _,
    ← mulVec_mulVec, unit_factor_cancel hj]


theorem red_trans {a b c : ℕ} (hab : a ∣ b) (hbc : b ∣ c) (v : V c) :
    red hab (red hbc v) = red (dvd_trans hab hbc) v := by
  funext i
  exact congrArg (fun h : ZMod c →+* ZMod a => h (v i)) (ZMod.castHom_comp hab hbc)

theorem red_self {a : ℕ} (v : V a) : red (dvd_refl a) v = v := by
  funext i
  simp [red, ZMod.castHom_self]

theorem R_pos (p : ℕ) : 0 < R p := by
  unfold R
  split <;> decide

theorem period_small {n d : ℕ} (v : V n) [NeZero n]
    (hd : 0 < d) (hu : (F n)^[d] v = v) (hl : ∀ k : Fin d, (F n)^[k.val] v = v → k.val = 0) :
    minimalPeriod (F n) v = d := by
  have hpos := minimalPeriod_pos_of_mem_periodicPts ((F_inj n).mem_periodicPts v)
  have hle := Nat.le_of_dvd hd (IsPeriodicPt.minimalPeriod_dvd (show IsPeriodicPt (F n) d v from hu))
  by_contra hn
  exact hpos.ne' (hl ⟨_, lt_of_le_of_ne hle hn⟩ iterate_minimalPeriod)

theorem period_div_pow {α : Type*} {f : α → α} {v : α} {p d k : ℕ}
    (hp : p.Prime) (hd : 0 < d) (hb : d ∣ minimalPeriod f v)
    (hu : IsPeriodicPt f (d*p^(k+1)) v) (hl : ¬ IsPeriodicPt f (d*p^k) v) :
    minimalPeriod f v = d*p^(k+1) := by
  obtain ⟨l, h⟩ := hb
  have hu' := hu.minimalPeriod_dvd
  rw [h, Nat.mul_dvd_mul_iff_left hd] at hu'
  have hl' : ¬ l ∣ p^k := by
    intro h'
    apply hl
    rw [isPeriodicPt_iff_minimalPeriod_dvd, h, Nat.mul_dvd_mul_iff_left hd]
    exact h'
  rw [h, Nat.eq_prime_pow_of_dvd_least_prime_pow hp hl' hu']

theorem reg_B {p : ℕ} (hp : p=2 ∨ p=3 ∨ p=7) :
    ∀ v : V p, intMat p (B p) *ᵥ v = 0 → v = 0 := by
  rcases hp with rfl | rfl | rfl <;> decide

theorem lifted_upper {p : ℕ} (hp : good p) (k : ℕ) (v : V (p^(R p+k))) :
    IsPeriodicPt (F _) (D p*p^k) v := by
  apply (lifted_period hp k 0 (by decide) v).mpr
  have : Subsingleton (ZMod (p^0)) := by simp; infer_instance
  exact Subsingleton.elim _ _

theorem lifted_period_gen {p : ℕ} (hp : good p) (k j m : ℕ) (hj : j ≤ 2)
    (hm : p^j = m) (hd : m ∣ p^(R p+k+j)) (v : V (p^(R p+k+j))) :
    IsPeriodicPt (F _) (D p*p^k) v ↔
    intMat m (B p) *ᵥ red hd v = 0 := by
  subst m
  exact lifted_period hp k j hj v

theorem lifted_one {p : ℕ} (hp : good p) (k : ℕ) (v : V (p^(R p+k+1))) :
    IsPeriodicPt (F _) (D p*p^k) v ↔
    intMat p (B p) *ᵥ red (m := p) (dvd_pow_self _ (by omega)) v = 0 :=
  lifted_period_gen hp k 1 p (by decide) (pow_one p) _ v

theorem matrix_cancel {n : ℕ} {a b : Matrix (Fin 2) (Fin 2) (ZMod n)}
    (h : b*a = 1) {v : V n} (hv : a *ᵥ v = 0) : v = 0 := by
  have hh := congrArg (fun w => b *ᵥ w) hv
  rwa [mulVec_mulVec, h, one_mulVec, mulVec_zero] at hh

theorem two_base (v : V 2) (hv : v ≠ 0) : minimalPeriod (F 2) v = 3 := by
  have hu : IsPeriodicPt (F 2) 3 v := by
    change (F 2)^[3] v = v
    rw [F_iter, show A (ZMod 2)^3 = 1 by decide, one_mulVec]
  have hd := hu.minimalPeriod_dvd
  rcases (Nat.dvd_prime (show Nat.Prime 3 by decide)).mp hd with hd|hd
  · exfalso
    have hf : IsPeriodicPt (F 2) 1 v := by rw [isPeriodicPt_iff_minimalPeriod_dvd, hd]
    have hz := (F_period_iff_intMatrix 2 1 v).mp hf
    exact hv (matrix_cancel (b := !![0,1;1,1]) (by decide) hz)
  · exact hd

theorem four_base (v : V 4) (hv : red (m := 2) (by decide) v ≠ 0) :
    minimalPeriod (F 4) v = 6 := by
  have hd := period_red (m := 2) (by decide : 2 ∣ 4) v
  rw [two_base _ hv] at hd
  have hu := lifted_upper (p := 2) (by simp [good]) 0 v
  have hu' : IsPeriodicPt (F 4) (3*2^(0+1)) v := hu
  apply period_div_pow (p := 2) (d := 3) (k := 0) (by decide) (by decide) hd hu'
  intro hl
  have hh := (F_period_iff_intMatrix 4 3 v).mp hl
  rw [show (A ℤ)^3 - 1 = (2:ℤ) • A ℤ by decide, intMat_smul, smul_mulVec', intMat_A] at hh
  have hz := (scale_zero_iff (p := 2) (by decide) 1 1 _).mp (show ((2:ZMod 4)^1) • (A (ZMod 4)*ᵥv) = 0 by simpa using hh)
  rw [← intMat_A 4] at hz
  have hz' : red (m := 2) (by decide : 2 ∣ 4) (intMat 4 (A ℤ)*ᵥv) = 0 := hz
  rw [red_intMat_mulVec, intMat_A] at hz'
  exact hv (matrix_cancel (b := !![1,1;1,0]) (by decide) hz')

theorem reg_base {p : ℕ} (hp : p=2 ∨ p=3 ∨ p=7)
    (v : V (p^R p)) (hv : red (m := p) (dvd_pow_self _ (R_pos p).ne') v ≠ 0) :
    minimalPeriod (F _) v = D p := by
  rcases hp with rfl|rfl|rfl
  · exact four_base v hv
  · have hv' : v ≠ 0 := by
      intro h
      apply hv
      rw [h]
      ext i
      simp [red]
    apply Function.minimalPeriod_eq_prime_pow (p := 2) (k := 2)
    · intro h
      exact hv' (matrix_cancel (b := !![1,0;0,1]) (by decide) ((F_period_iff_intMatrix 3 4 v).mp h))
    · exact lifted_upper (p := 3) (by simp [good]) 0 v
  · have hv' : v ≠ 0 := by
      intro h
      apply hv
      rw [h]
      ext i
      simp [red]
    apply Function.minimalPeriod_eq_prime_pow (p := 2) (k := 3)
    · intro h
      exact hv' (matrix_cancel (b := !![3,0;0,3]) (by decide) ((F_period_iff_intMatrix 7 8 v).mp h))
    · exact lifted_upper (p := 7) (by simp [good]) 0 v

theorem reg_period {p k : ℕ} (hp : p=2 ∨ p=3 ∨ p=7) (v : V (p^(R p+k)))
    (hv : red (m := p) (dvd_pow_self _ (by have := R_pos p; omega)) v ≠ 0) :
    minimalPeriod (F _) v = D p*p^k := by
  have hg : good p := by rcases hp with h|h|h <;> simp [good, h]
  have : NeZero (p^R p) := ⟨pow_ne_zero _ (good_prime hg).ne_zero⟩
  cases k with
  | zero => simpa using reg_base hp v hv
  | succ k =>
    let h : p^R p ∣ p^(R p+(k+1)) := pow_dvd_pow _ (by omega)
    have hb : red (m := p) (dvd_pow_self _ (R_pos p).ne') (red h v) ≠ 0 := by
      rwa [red_trans]
    have hd := period_red h v
    rw [reg_base hp _ hb] at hd
    apply period_div_pow (good_prime hg) (by rcases hp with rfl|rfl|rfl <;> decide) hd
      (lifted_upper hg (k+1) v)
    intro hl
    exact hv (reg_B hp _ ((lifted_one hg k v).mp hl))

def eig (v : V 5) : Prop := intMat 5 (B 5) *ᵥ v = 0

instance (v : V 5) : Decidable (eig v) := inferInstanceAs (Decidable (_ = _))

theorem five_base (v : V 5) (hv : v ≠ 0) :
    minimalPeriod (F 5) v = if eig v then 4 else 20 := by
  have hu : IsPeriodicPt (F 5) 20 v := lifted_upper (p := 5) (by simp [good]) 0 v
  have hd := hu.minimalPeriod_dvd
  have hn : ¬ minimalPeriod (F 5) v ∣ 10 := by
    intro h
    have hf := (isPeriodicPt_iff_minimalPeriod_dvd).mpr h
    exact hv (matrix_cancel (b := !![2,0;0,2]) (by decide) ((F_period_iff_intMatrix 5 10 v).mp hf))
  have hcases : minimalPeriod (F 5) v = 4 ∨ minimalPeriod (F 5) v = 20 := by
    have ht := Nat.le_of_dvd (by decide : 0 < 20) hd
    generalize minimalPeriod (F 5) v = x at *
    interval_cases x <;> simp_all
  have he : IsPeriodicPt (F 5) 4 v ↔ eig v := by
    rw [F_period_iff_intMatrix, eig]
    rw [show intMat 5 (A ℤ ^ 4 - 1) = intMat 5 (B 5) by decide]
  by_cases h : eig v
  · rw [if_pos h]
    have hh := (he.mpr h).minimalPeriod_dvd
    rcases hcases with hc|hc <;> simp_all
  · rw [if_neg h]
    rcases hcases with hc|hc
    · exact False.elim (h (he.mp ((isPeriodicPt_iff_minimalPeriod_dvd).mpr (by rw [hc]))))
    · exact hc

theorem five_B25 (v : V 25) (hv : red (m := 5) (by decide) v ≠ 0) :
    intMat 25 (B 5) *ᵥ v ≠ 0 := by
  intro h
  have hh := congrArg (fun w => (!![-2189,1353;1353,-836] : Matrix (Fin 2) (Fin 2) (ZMod 25)) *ᵥ w) h
  rw [mulVec_mulVec, show (!![-2189,1353;1353,-836] : Matrix (Fin 2) (Fin 2) (ZMod 25)) * intMat 25 (B 5) =
    (5:ZMod 25) • 1 by decide, smul_mulVec', one_mulVec, mulVec_zero] at hh
  exact hv ((scale_zero_iff (p := 5) (by decide) 1 1 v).mp (by simpa using hh))

theorem five_A4_25 (v : V 25) (hv : red (m := 5) (by decide) v ≠ 0) :
    (F 25)^[4] v ≠ v := by
  intro h
  have hz := (F_period_iff_intMatrix 25 4 v).mp h
  have hh := congrArg (fun w => (!![-4,3;3,-1] : Matrix (Fin 2) (Fin 2) (ZMod 25)) *ᵥ w) hz
  rw [mulVec_mulVec, show (!![-4,3;3,-1] : Matrix (Fin 2) (Fin 2) (ZMod 25)) * intMat 25 (A ℤ^4-1) =
    (5:ZMod 25) • 1 by decide, smul_mulVec', one_mulVec, mulVec_zero] at hh
  exact hv ((scale_zero_iff (p := 5) (by decide) 1 1 v).mp (by simpa using hh))


theorem upper_gen {p k l : ℕ} (hp : good p) (hl : R p+k=l) (v : V (p^l)) :
    IsPeriodicPt (F _) (D p*p^k) v := by
  subst l
  exact lifted_upper hp k v

theorem one_gen {p k l : ℕ} (hp : good p) (hl : R p+k+1=l) (v : V (p^l))
    (h : p ∣ p^l) : IsPeriodicPt (F _) (D p*p^k) v ↔
      intMat p (B p) *ᵥ red h v = 0 := by
  subst l
  exact lifted_one hp k v

theorem two_gen {k l : ℕ} (hl : R 5+k+2=l) (v : V (5^l)) (h : 25 ∣ 5^l) :
    IsPeriodicPt (F _) (20*5^k) v ↔ intMat 25 (B 5) *ᵥ red h v = 0 := by
  subst l
  exact lifted_period_gen (p := 5) (by simp [good]) k 2 25 (by decide) (by decide) h v

theorem reg_gen {p k l : ℕ} (hp : p=2 ∨ p=3 ∨ p=7) (hl : R p+k=l) (v : V (p^l))
    (h : p ∣ p^l) (hv : red h v ≠ 0) : minimalPeriod (F _) v = D p*p^k := by
  subst l
  exact reg_period hp v hv

theorem five_exp (k : ℕ) : 20 * 5^k = 4 * 5^(k+1) := by rw [pow_succ]; ring

theorem five_period (n : ℕ) (v : V (5^(n+1)))
    (hv : red (m := 5) (dvd_pow_self _ (Nat.succ_ne_zero n)) v ≠ 0) :
    minimalPeriod (F _) v =
      (if eig (red (m := 5) (dvd_pow_self _ (Nat.succ_ne_zero n)) v)
        then 4*5^n else 20*5^n) := by
  cases n with
  | zero => simpa [red_self] using five_base v (by simpa [red_self] using hv)
  | succ n =>
    let e := red (m := 5) (dvd_pow_self _ (Nat.succ_ne_zero (n+1))) v
    have hbase := period_red (m := 5) (dvd_pow_self 5 (Nat.succ_ne_zero (n+1))) v
    change minimalPeriod (F 5) e ∣ _ at hbase
    rw [five_base e hv] at hbase
    have h4 : 4 ∣ minimalPeriod (F _) v := by
      split at hbase
      · exact hbase
      · exact dvd_trans (by decide : 4 ∣ 20) hbase
    have hu : IsPeriodicPt (F _) (20 * 5^(n+1)) v :=
      upper_gen (p := 5) (k := n+1) (by simp [good]) (by simp [R]; omega) v
    have hm : IsPeriodicPt (F _) (20*5^n) v ↔ eig e :=
      one_gen (p := 5) (k := n) (by simp [good]) (by simp [R]; omega) v _
    change minimalPeriod (F _) v = if eig e then _ else _
    by_cases he : eig e
    · rw [if_pos he, ← five_exp]
      have hup := hm.mpr he
      rw [five_exp] at hup
      rw [five_exp]
      apply period_div_pow (p := 5) (d := 4) (k := n) (by decide) (by decide) h4 hup
      cases n with
      | zero => exact five_A4_25 v hv
      | succ n =>
        rw [← five_exp]
        intro hl
        have hh := (two_gen (k := n) (by simp [R]; omega) v
          (pow_dvd_pow 5 (by omega) : 5^2 ∣ 5^(n+1+1+1))).mp hl
        apply five_B25 _ _ hh
        rw [red_trans]
        exact hv
    · rw [if_neg he, five_exp]
      rw [five_exp] at hu
      apply period_div_pow (p := 5) (d := 4) (k := n+1) (by decide) (by decide) h4 hu
      rw [← five_exp]
      exact fun h => he (hm.mp h)

def E (p : ℕ) := if p=2 then 3 else if p=3 then 8 else 16

theorem reg_period_n {p : ℕ} (hp : p=2 ∨ p=3 ∨ p=7) (n : ℕ) (v : V (p^(n+1)))
    (hv : red (m := p) (dvd_pow_self _ (Nat.succ_ne_zero n)) v ≠ 0) :
    minimalPeriod (F _) v = E p*p^n := by
  rcases hp with rfl|rfl|rfl
  · cases n with
    | zero => simpa [E, red_self] using two_base v (by simpa [red_self] using hv)
    | succ n =>
      have hh := reg_gen (p := 2) (k := n) (by simp) (by simp [R]; omega) v _ hv
      rw [hh]
      change 6*2^n = 3*2^(n+1)
      rw [pow_succ]
      ring
  · exact reg_gen (p := 3) (k := n) (by simp) (by simp [R]; omega) v _ hv
  · exact reg_gen (p := 7) (k := n) (by simp) (by simp [R]; omega) v _ hv

theorem val_finEquiv (n : ℕ) [NeZero n] (x : Fin n) :
    (ZMod.finEquiv n x).val = x.val := by
  cases n
  · exact Fin.elim0 x
  · rfl

def digitScalar (p m : ℕ) [NeZero p] [NeZero m] :
    ZMod m × ZMod p ≃ ZMod (m*p) :=
  have : NeZero (m*p) := ⟨mul_ne_zero (NeZero.ne m) (NeZero.ne p)⟩
  (Equiv.prodCongr (ZMod.finEquiv m).symm.toEquiv (ZMod.finEquiv p).symm.toEquiv).trans
    (finProdFinEquiv.trans (ZMod.finEquiv (m*p)).toEquiv)

theorem digitScalar_val (p m : ℕ) [NeZero p] [NeZero m] (x : ZMod m) (y : ZMod p) :
    (digitScalar p m (x,y)).val = y.val + p*x.val := by
  change (ZMod.finEquiv (m*p) (finProdFinEquiv
    ((ZMod.finEquiv m).symm x, (ZMod.finEquiv p).symm y))).val = _
  rw [val_finEquiv]
  change ((ZMod.finEquiv p).symm y).val + p * ((ZMod.finEquiv m).symm x).val = _
  have hx := val_finEquiv m ((ZMod.finEquiv m).symm x)
  have hy := val_finEquiv p ((ZMod.finEquiv p).symm y)
  rw [(ZMod.finEquiv m).apply_symm_apply] at hx
  rw [(ZMod.finEquiv p).apply_symm_apply] at hy
  rw [← hx, ← hy]

def digits (p m : ℕ) [NeZero p] [NeZero m] : V p × V m ≃ V (m*p) where
  toFun x i := digitScalar p m (x.2 i,x.1 i)
  invFun v := (fun i => ((digitScalar p m).symm (v i)).2, fun i => ((digitScalar p m).symm (v i)).1)
  left_inv x := by ext i <;> simp
  right_inv v := by ext i; simp

theorem digits_red (p m : ℕ) [NeZero p] [NeZero m] (x : V p × V m) :
    red (m := p) (dvd_mul_left p m) (digits p m x) = x.1 := by
  have : NeZero (m*p) := ⟨mul_ne_zero (NeZero.ne m) (NeZero.ne p)⟩
  funext i
  change ZMod.castHom _ (ZMod p) (digitScalar p m (x.2 i,x.1 i)) = x.1 i
  rw [ZMod.castHom_apply, ← ZMod.natCast_val, digitScalar_val, Nat.cast_add, Nat.cast_mul,
    ZMod.natCast_self, zero_mul, add_zero, ZMod.natCast_zmod_val]

theorem digits_zero_semiconj (p m : ℕ) [NeZero p] [NeZero m] :
    Semiconj (fun v => digits p m (0,v)) (F m) (F (m*p)) := by
  have : NeZero (m*p) := ⟨mul_ne_zero (NeZero.ne m) (NeZero.ne p)⟩
  intro v
  funext i
  apply ZMod.val_injective _
  fin_cases i
  · change (digitScalar p m (F m v 0,0)).val = (F (m*p) (digits p m (0,v)) 0).val
    rw [(F_coord _ _).1, (F_coord _ _).1]
    rfl
  · change (digitScalar p m (F m v 1,0)).val = (F (m*p) (digits p m (0,v)) 1).val
    rw [(F_coord _ _).2, (F_coord _ _).2, digitScalar_val, ZMod.val_add, ZMod.val_add]
    change _ = ((digitScalar p m (v 0,0)).val + (digitScalar p m (v 1,0)).val) % (m*p)
    simp only [digitScalar_val, ZMod.val_zero, zero_add, ← Nat.mul_add]
    rw [Nat.mul_comm m p, Nat.mul_mod_mul_left]


noncomputable def S (n : ℕ) [NeZero n] (g : ℕ → ℚ) : ℚ :=
  ∑ v : V n, g (minimalPeriod (F n) v)

theorem S_one (g : ℕ → ℚ) : S 1 g = g 1 := by
  unfold S
  have h : ∀ v : V 1, minimalPeriod (F 1) v = 1 := fun v =>
    minimalPeriod_eq_one_iff_isFixedPt.mpr (Subsingleton.elim _ _)
  simp [h, V]

theorem digits_zero_period (p m : ℕ) [NeZero p] [NeZero m] (v : V m) :
    minimalPeriod (F (m*p)) (digits p m (0,v)) = minimalPeriod (F m) v :=
  period_eq_of_semiconj (fun _x _y h => congrArg Prod.snd ((digits p m).injective h))
    (digits_zero_semiconj p m) v

theorem S_step (p m : ℕ) [NeZero p] [NeZero m] (g : ℕ → ℚ) (P : V p → ℕ)
    (h : ∀ x : V p, x ≠ 0 → ∀ w : V m, minimalPeriod (F (m*p)) (digits p m (x,w)) = P x) :
    S (m*p) g = S m g + (m:ℚ)^2 * ∑ x ∈ univ.erase (0:V p), g (P x) := by
  classical
  unfold S
  rw [← (digits p m).sum_comp, Fintype.sum_prod_type]
  rw [← sum_erase_add _ _ (mem_univ (0:V p))]
  simp only [digits_zero_period]
  rw [add_comm, mul_sum]
  congr 1
  apply sum_congr rfl
  intro x hx
  have hx' := (mem_erase.mp hx).1
  simp only [h x hx', sum_const, card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  rfl

theorem S_reg {p : ℕ} [NeZero p] (hp : p=2 ∨ p=3 ∨ p=7) (n : ℕ) (g : ℕ → ℚ) :
    S (p^(n+1)) g = S (p^n) g + (p:ℚ)^(2*n) * ((p:ℚ)^2-1) * g (E p*p^n) := by
  change S (p^n*p) g = _
  rw [S_step p (p^n) g (fun _ => E p*p^n)]
  · simp only [sum_const, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fun,
      Fintype.card_fin, ZMod.card, nsmul_eq_mul]
    have hcast : (0:ℕ) < p^2 := by rcases hp with rfl|rfl|rfl <;> decide
    push_cast [Nat.cast_sub (by omega : 1 ≤ p^2)]
    rw [Nat.mul_comm 2 n, pow_mul]
    ring
  · intro x hx w
    apply reg_period_n hp n
    change red (m := p) (dvd_mul_left p (p^n)) (digits p (p^n) (x,w)) ≠ 0
    rw [digits_red]
    exact hx

theorem S_two (n : ℕ) (g : ℕ → ℚ) :
    S (2^(n+1)) g = S (2^n) g + (2:ℚ)^(2*n)*3*g (3*2^n) := by
  have h := S_reg (p := 2) (by simp) n g
  norm_num [E] at h
  exact h

theorem S_three (n : ℕ) (g : ℕ → ℚ) :
    S (3^(n+1)) g = S (3^n) g + (3:ℚ)^(2*n)*8*g (8*3^n) := by
  have h := S_reg (p := 3) (by simp) n g
  norm_num [E] at h
  exact h

theorem S_seven (n : ℕ) (g : ℕ → ℚ) :
    S (7^(n+1)) g = S (7^n) g + (7:ℚ)^(2*n)*48*g (16*7^n) := by
  have h := S_reg (p := 7) (by simp) n g
  norm_num [E] at h
  exact h

theorem S_five (n : ℕ) (g : ℕ → ℚ) :
    S (5^(n+1)) g = S (5^n) g +
      (5:ℚ)^(2*n) * (4*g (4*5^n)+20*g (20*5^n)) := by
  change S (5^n*5) g = _
  rw [S_step 5 (5^n) g (fun x => if eig x then 4*5^n else 20*5^n)]
  · have h₁ : ((univ.erase (0:V 5)).filter eig).card = 4 := by decide
    have h₂ : ((univ.erase (0:V 5)).filter (fun x => ¬ eig x)).card = 20 := by decide
    rw [← sum_filter_add_sum_filter_not (univ.erase (0:V 5)) eig]
    simp only [apply_ite g]
    rw [sum_congr rfl (fun x hx => if_pos (mem_filter.mp hx).2),
      sum_congr rfl (fun x hx => if_neg (mem_filter.mp hx).2), sum_const, sum_const, h₁, h₂]
    push_cast
    rw [Nat.mul_comm 2 n, pow_mul]
    ring
  · intro x hx w
    have hred : red (m := 5) (dvd_mul_left 5 (5^n)) (digits 5 (5^n) (x,w)) = x := digits_red _ _ _
    have hv : red (m := 5) (dvd_pow_self 5 (Nat.succ_ne_zero n)) (digits 5 (5^n) (x,w)) ≠ 0 := by
      change red (m := 5) (dvd_mul_left 5 (5^n)) (digits 5 (5^n) (x,w)) ≠ 0
      rwa [hred]
    have h := five_period n (digits 5 (5^n) (x,w)) hv
    change minimalPeriod (F (5^n*5)) (digits 5 (5^n) (x,w)) =
      (if eig (red (m := 5) (dvd_mul_left 5 (5^n)) (digits 5 (5^n) (x,w))) then _ else _) at h
    rwa [hred] at h

def crtVec {m n : ℕ} (h : m.Coprime n) : V (m*n) ≃ V m × V n where
  toFun v := (fun i => (ZMod.chineseRemainder h (v i)).1, fun i => (ZMod.chineseRemainder h (v i)).2)
  invFun v i := (ZMod.chineseRemainder h).symm (v.1 i, v.2 i)
  left_inv v := by funext i; simp
  right_inv v := by ext i <;> simp

theorem crt_semiconj {m n : ℕ} (h : m.Coprime n) :
    Semiconj (crtVec h) (F (m*n)) (Prod.map (F m) (F n)) := by
  intro v
  apply Prod.ext
  · funext i
    fin_cases i
    · change (ZMod.chineseRemainder h (F _ v 0)).1 = F m (fun i => (ZMod.chineseRemainder h (v i)).1) 0
      rw [(F_coord _ _).1, (F_coord _ _).1]
    · change (ZMod.chineseRemainder h (F _ v 1)).1 = F m (fun i => (ZMod.chineseRemainder h (v i)).1) 1
      rw [(F_coord _ _).2, (F_coord _ _).2, map_add]
      rfl
  · funext i
    fin_cases i
    · change (ZMod.chineseRemainder h (F _ v 0)).2 = F n (fun i => (ZMod.chineseRemainder h (v i)).2) 0
      rw [(F_coord _ _).1, (F_coord _ _).1]
    · change (ZMod.chineseRemainder h (F _ v 1)).2 = F n (fun i => (ZMod.chineseRemainder h (v i)).2) 1
      rw [(F_coord _ _).2, (F_coord _ _).2, map_add]
      rfl

theorem S_mul {m n : ℕ} [NeZero m] [NeZero n] (h : m.Coprime n) (g : ℕ → ℚ) :
    S (m*n) g = S m (fun a => S n (fun b => g (a.lcm b))) := by
  classical
  unfold S
  rw [← (crtVec h).symm.sum_comp, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro x hx
  apply sum_congr rfl
  intro y hy
  congr 1
  have hh := period_eq_of_semiconj (crtVec h).injective (crt_semiconj h) ((crtVec h).symm (x,y))
  rw [Equiv.apply_symm_apply, minimalPeriod_prodMap] at hh
  exact hh.symm


theorem S2 (g : ℕ → ℚ) : S 2 g = g 1 + 3*g 3 := by
  have h := S_two 0 g
  norm_num [S_one] at h
  exact h

theorem S3 (g : ℕ → ℚ) : S 3 g = g 1 + 8*g 8 := by
  have h := S_three 0 g
  norm_num [S_one] at h
  exact h

theorem S4 (g : ℕ → ℚ) : S 4 g = g 1 + 3*g 3 + 12*g 6 := by
  have h := S_two 1 g
  norm_num [S2] at h
  exact h

theorem S5 (g : ℕ → ℚ) : S 5 g = g 1 + 4*g 4 + 20*g 20 := by
  have h := S_five 0 g
  norm_num [S_one] at h
  linarith

theorem S6 (g : ℕ → ℚ) : S 6 g = g 1 + 3*g 3 + 8*g 8 + 24*g 24 := by
  change S (2*3) g = _
  rw [S_mul (by decide : Nat.Coprime 2 3), S2, S3, S3]
  change g 1 + 8*g 8 + 3*(g 3+8*g 24) = _
  ring

theorem S10 (g : ℕ → ℚ) : S 10 g =
    g 1 + 3*g 3 + 4*g 4 + 12*g 12 + 20*g 20 + 60*g 60 := by
  change S (2*5) g = _
  rw [S_mul (by decide : Nat.Coprime 2 5), S2, S5, S5]
  change g 1 + 4*g 4 + 20*g 20 + 3*(g 3+4*g 12+20*g 60) = _
  ring

noncomputable def W (n : ℕ) [NeZero n] (t : ℕ) : ℚ := S n fun r => 1/(t.lcm r : ℚ)

theorem a_W (n : ℕ) [NeZero n] :
    (OMA.S_oeis_a015134.a n : ℚ) = W n 1 := by
  rw [a_sum, W, S]
  simp

theorem a_prod {m n : ℕ} [NeZero m] [NeZero n] (h : m.Coprime n) :
    (OMA.S_oeis_a015134.a (m*n) : ℚ) = S m (W n) := by
  rw [a_sum]
  change S (m*n) (fun r => 1/(r:ℚ)) = _
  rw [S_mul h]
  rfl

theorem lcm_pow_cop {t d p : ℕ} (ht : 0 < t) (h : t.Coprime p) (n : ℕ) :
    t.lcm (d*p^n) = t.lcm d * p^n := by
  have h1 := Nat.gcd_mul_lcm t (d*p^n)
  rw [((h.pow_right n).symm).gcd_mul_right_cancel_right d] at h1
  apply Nat.eq_of_mul_eq_mul_left (Nat.gcd_pos_of_pos_left d ht)
  rw [h1, ← Nat.mul_assoc (t.gcd d), Nat.gcd_mul_lcm, Nat.mul_assoc]

theorem W_reg {p : ℕ} [NeZero p] (hp : p=2∨p=3∨p=7) (t : ℕ)
    (ht : 0 < t) (hc : t.Coprime p) (n : ℕ) :
    W (p^n) t = 1/(t:ℚ) + ((p:ℚ)+1)/(t.lcm (E p):ℚ)*((p:ℚ)^n-1) := by
  induction n with
  | zero => simp [W, S_one]
  | succ n ih =>
    rw [W, S_reg hp, ← W, ih, lcm_pow_cop ht hc, Nat.cast_mul, Nat.cast_pow,
      show 2*n = n*2 by omega, pow_mul, pow_succ]
    have hq : (t.lcm (E p):ℚ) ≠ 0 := by
      exact_mod_cast (Nat.lcm_ne_zero ht.ne' (by rcases hp with rfl|rfl|rfl <;> decide))
    have hp0 : (p:ℚ)^n ≠ 0 := by
      have hh : p ≠ 0 := NeZero.ne p
      positivity
    field_simp
    ring

theorem W_five (t : ℕ) (ht : 0 < t) (hc : t.Coprime 5) (n : ℕ) :
    W (5^n) t = 1/(t:ℚ) + (1/(t.lcm 4:ℚ)+5/(t.lcm 20:ℚ))*((5:ℚ)^n-1) := by
  induction n with
  | zero => simp [W, S_one]
  | succ n ih =>
    rw [W, S_five, ← W, ih, lcm_pow_cop ht hc, lcm_pow_cop ht hc, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow,
      show 2*n=n*2 by omega, pow_mul, pow_succ]
    have h4 : (t.lcm 4:ℚ) ≠ 0 := by exact_mod_cast Nat.lcm_ne_zero ht.ne' (by decide : (4:ℕ) ≠ 0)
    have h20 : (t.lcm 20:ℚ) ≠ 0 := by exact_mod_cast Nat.lcm_ne_zero ht.ne' (by decide : (20:ℕ) ≠ 0)
    have h5 : (5:ℚ)^n ≠ 0 := by positivity
    field_simp
    ring

theorem W_three_div (t : ℕ) (ht : 0 < t) (hc : t.Coprime 3) (n : ℕ) :
    W (3^(n+1)) (t*3) =
      1/(↑(t*3):ℚ)+8/(Nat.lcm (t*3) 8:ℚ) +
        4/(t.lcm 8:ℚ)*((3:ℚ)^(n+1)-3) := by
  induction n with
  | zero =>
    change W 3 (t*3) = _
    norm_num [W, S3]
    ring
  | succ n ih =>
    rw [W, S_three, ← W, ih]
    have hl : (t*3).lcm (8*3^(n+1)) = (t.lcm 8)*3^(n+1) := by
      rw [pow_succ, ← Nat.mul_assoc, Nat.lcm_mul_right, lcm_pow_cop ht hc, Nat.mul_assoc, ← pow_succ]
    rw [hl]
    push_cast
    rw [show 2*(n+1)=(n+1)*2 by ring, pow_mul, pow_succ (3:ℚ) (n+1)]
    have h8 : (t.lcm 8:ℚ) ≠ 0 := by exact_mod_cast Nat.lcm_ne_zero ht.ne' (by decide : (8:ℕ) ≠ 0)
    have h3 : (3:ℚ)^(n+1) ≠ 0 := by positivity
    field_simp
    ring

theorem W_two_eight (n : ℕ) (hn : 3 ≤ n) :
    W (2^n) 8 = (2:ℚ)^n-21/4 := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hn' : 3 ≤ n
    · rw [W, S_two, ← W, ih hn']
      have h : 8 ∣ 3*2^n := dvd_trans (pow_dvd_pow 2 hn') (dvd_mul_left _ _)
      rw [Nat.lcm_eq_right h, Nat.cast_mul, Nat.cast_pow, show 2*n=n*2 by omega,
        pow_mul, pow_succ]
      have h2 : (2:ℚ)^n ≠ 0 := by positivity
      field_simp
      ring
    · have h : n=2 := by omega
      subst n
      rw [W, S_two 2, S_two 1, S_two 0]
      norm_num [S_one, Nat.lcm]

end OMA.AuxStep

open OMA.AuxStep

theorem OMA.solution : OMA.R_oeis_a015134_R1.H1 := by
  unfold OMA.R_oeis_a015134_R1.H1 OMA.S_oeis_a015134.Bartell2023
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n hn
    rw [a_prod ((show Nat.Coprime 3 2 by decide).pow_right n), S3,
      W_reg (p := 2) (by simp) 1 (by decide) (by decide) n, W_two_eight n hn]
    norm_num [E, Nat.lcm]
    ring
  · intro n
    rw [a_W, W_reg (p := 3) (by simp) 1 (by decide) (by decide) n]
    norm_num [E, Nat.lcm]
    ring
  · intro n hn
    cases n with
    | zero => omega
    | succ n =>
      rw [a_prod ((show Nat.Coprime 2 3 by decide).pow_right (n+1)), S2,
        W_reg (p := 3) (by simp) 1 (by decide) (by decide) (n+1)]
      have h := W_three_div 1 (by decide) (by decide) n
      change W (3^(n+1)) 3 = _ at h
      rw [h]
      norm_num [E, Nat.lcm]
      ring
  · intro n
    rw [a_prod ((show Nat.Coprime 5 3 by decide).pow_right n), S5,
      W_reg (p := 3) (by simp) 1 (by decide) (by decide) n,
      W_reg (p := 3) (by simp) 4 (by decide) (by decide) n,
      W_reg (p := 3) (by simp) 20 (by decide) (by decide) n]
    norm_num [E, Nat.lcm]
    rw [pow_add]
    ring
  · intro n hn
    cases n with
    | zero => omega
    | succ n =>
      rw [a_prod ((show Nat.Coprime 10 3 by decide).pow_right (n+1)), S10,
        W_reg (p := 3) (by simp) 1 (by decide) (by decide) (n+1),
        W_reg (p := 3) (by simp) 4 (by decide) (by decide) (n+1),
        W_reg (p := 3) (by simp) 20 (by decide) (by decide) (n+1)]
      have h1 := W_three_div 1 (by decide) (by decide) n
      have h4 := W_three_div 4 (by decide) (by decide) n
      have h20 := W_three_div 20 (by decide) (by decide) n
      change W (3^(n+1)) 3 = _ at h1
      change W (3^(n+1)) 12 = _ at h4
      change W (3^(n+1)) 60 = _ at h20
      rw [h1, h4, h20]
      norm_num [E, Nat.lcm, pow_succ]
      ring
  · intro n
    rw [a_W, W_five 1 (by decide) (by decide) n]
    norm_num [Nat.lcm]
    ring
  · intro n
    rw [a_prod ((show Nat.Coprime 2 5 by decide).pow_right n), S2,
      W_five 1 (by decide) (by decide) n, W_five 3 (by decide) (by decide) n]
    norm_num [Nat.lcm]
    ring
  · intro n
    rw [a_prod ((show Nat.Coprime 3 5 by decide).pow_right n), S3,
      W_five 1 (by decide) (by decide) n, W_five 8 (by decide) (by decide) n]
    norm_num [Nat.lcm, pow_succ]
    ring
  · intro n
    rw [a_prod ((show Nat.Coprime 4 5 by decide).pow_right n), S4,
      W_five 1 (by decide) (by decide) n, W_five 3 (by decide) (by decide) n,
      W_five 6 (by decide) (by decide) n]
    norm_num [Nat.lcm]
    ring
  · intro n
    rw [a_prod ((show Nat.Coprime 6 5 by decide).pow_right n), S6,
      W_five 1 (by decide) (by decide) n, W_five 3 (by decide) (by decide) n,
      W_five 8 (by decide) (by decide) n, W_five 24 (by decide) (by decide) n]
    norm_num [Nat.lcm, pow_succ]
    ring
  · intro n
    rw [a_W, W_reg (p := 7) (by simp) 1 (by decide) (by decide) n]
    norm_num [E, Nat.lcm]
    ring
  · intro n
    rw [a_prod ((show Nat.Coprime 2 7 by decide).pow_right n), S2,
      W_reg (p := 7) (by simp) 1 (by decide) (by decide) n,
      W_reg (p := 7) (by simp) 3 (by decide) (by decide) n]
    norm_num [E, Nat.lcm]
    ring
