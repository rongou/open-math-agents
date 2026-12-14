import OMAStatements.S_mo_323669
import Mathlib
-- Credit: @pankajarm
namespace X187w3B

open OMA.S_mo_323669

/-! ### Part 1 -/

lemma pM_zero (p M : Nat) : ((p : ZMod (p ^ M)) ^ M) = 0 := by
  rw [← Nat.cast_pow, ZMod.natCast_self]

lemma part1 (n p m M : Nat) (hm : 1 ≤ m)
    (W : Submodule (ZMod (p ^ M)) (Fin n → ZMod (p ^ M))) (hW : IsPrimitiveSubmodule W) :
    ((∀ g : Matrix (Fin n) (Fin n) (ZMod (p ^ M)),
        InCongruenceSubgroup n p m M g → ∀ v ∈ W, g.mulVec v ∈ W) ↔
      (∀ v : Fin n → ZMod (p ^ M), (p ^ m : ZMod (p ^ M)) • v ∈ W)) := by
  constructor
  · intro h u
    obtain ⟨w, hw, i, hi⟩ := hW
    let r : Fin n → ZMod (p ^ M) := Pi.single i (w i)⁻¹
    let A : Matrix (Fin n) (Fin n) (ZMod (p ^ M)) :=
      Matrix.replicateCol Unit u * Matrix.replicateRow Unit r
    have hrw : r ⬝ᵥ w = 1 := by
      simp only [r, dotProduct, Pi.single_apply]
      rw [Finset.sum_eq_single i]
      · simp [ZMod.inv_mul_of_unit _ hi]
      · intro b _ hb; simp [hb]
      · simp
    have hAw : A.mulVec w = u := by
      funext a
      simp only [A, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.replicateCol_apply,
        Matrix.replicateRow_apply, Finset.univ_unique, Finset.sum_singleton]
      rw [show (∑ x, u a * r x * w x) = u a * (r ⬝ᵥ w) by
        rw [dotProduct, Finset.mul_sum]; congr 1; funext x; ring]
      rw [hrw, mul_one]
    have hg : InCongruenceSubgroup n p m M (1 + (p ^ m : ZMod (p ^ M)) • A) := by
      refine ⟨?_, A, rfl⟩
      have e : (1 + (p ^ m : ZMod (p ^ M)) • A) =
          1 + Matrix.replicateCol Unit ((p ^ m : ZMod (p ^ M)) • u) *
            Matrix.replicateRow Unit r := by
        simp only [A, Matrix.smul_mul]
        congr 2
        ext a b
        simp [Matrix.replicateCol_apply]
      rw [e, Matrix.det_one_add_replicateCol_mul_replicateRow, dotProduct_smul]
      apply IsNilpotent.isUnit_one_add
      refine ⟨M, ?_⟩
      rw [smul_eq_mul, mul_pow, ← pow_mul]
      have : m * M = M + (m * M - M) := by
        have : M ≤ m * M := Nat.le_mul_of_pos_left M hm
        omega
      rw [this, pow_add, pM_zero, zero_mul, zero_mul]
    have := h _ hg w hw
    rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, hAw] at this
    have h2 := W.sub_mem this hw
    rwa [add_sub_cancel_left] at h2
  · rintro h g ⟨-, A, rfl⟩ v hv
    rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
    exact W.add_mem hv (h _)

/-! ### Part 2: counting -/

section
variable {p m : Nat}

lemma dvd_val_of (hp : p.Prime) {j : Nat} (hj : j ≤ m) {z : ZMod (p ^ m)}
    (h : ∃ t : ZMod (p ^ m), z = (p : ZMod (p ^ m)) ^ j * t) : p ^ j ∣ z.val := by
  haveI : NeZero (p ^ m) := ⟨pow_ne_zero _ hp.ne_zero⟩
  obtain ⟨t, rfl⟩ := h
  have hd : p ^ j ∣ p ^ m := pow_dvd_pow p hj
  rw [ZMod.val_mul, ← Nat.cast_pow, ZMod.val_natCast]
  exact (Nat.dvd_mod_iff hd).mpr (Dvd.dvd.mul_right ((Nat.dvd_mod_iff hd).mpr dvd_rfl) _)

lemma of_dvd_val (hp : p.Prime) {j : Nat} {z : ZMod (p ^ m)} (h : p ^ j ∣ z.val) :
    ∃ t : ZMod (p ^ m), z = (p : ZMod (p ^ m)) ^ j * t := by
  haveI : NeZero (p ^ m) := ⟨pow_ne_zero _ hp.ne_zero⟩
  obtain ⟨q, hq⟩ := h
  refine ⟨q, ?_⟩
  rw [← ZMod.natCast_zmod_val z, hq]
  push_cast; ring

lemma pow_le_of (hp : p.Prime) {j j' : Nat} (hj' : j' ≤ m)
    (h : ∃ t : ZMod (p ^ m), (p : ZMod (p ^ m)) ^ j = (p : ZMod (p ^ m)) ^ j' * t) :
    j' ≤ j := by
  have hd := dvd_val_of hp hj' h
  by_contra hlt
  push Not at hlt
  have hlt' : p ^ j < p ^ m := Nat.pow_lt_pow_right hp.one_lt (by omega)
  rw [← Nat.cast_pow, ZMod.val_natCast_of_lt hlt'] at hd
  have := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hd
  omega

lemma isUnit_of_not_dvd (hp : p.Prime) {z : ZMod (p ^ m)} (h : ¬ p ∣ z.val) : IsUnit z := by
  haveI : NeZero (p ^ m) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hc : Nat.Coprime z.val (p ^ m) :=
    Nat.Coprime.pow_right m (Nat.coprime_comm.mp ((hp.coprime_iff_not_dvd).mpr h))
  have := (ZMod.unitOfCoprime z.val hc).isUnit
  rwa [ZMod.coe_unitOfCoprime, ZMod.natCast_zmod_val] at this

lemma factor (hp : p.Prime) (z : ZMod (p ^ m)) :
    ∃ (e : Nat) (u : ZMod (p ^ m)), IsUnit u ∧ z = (p : ZMod (p ^ m)) ^ e * u := by
  haveI : NeZero (p ^ m) := ⟨pow_ne_zero _ hp.ne_zero⟩
  by_cases hz : z = 0
  · exact ⟨m, 1, isUnit_one, by rw [hz, pM_zero, zero_mul]⟩
  · have hv : z.val ≠ 0 := by rwa [ZMod.val_ne_zero]
    obtain ⟨e, r, hr, hre⟩ := Nat.exists_eq_pow_mul_and_not_dvd hv p hp.ne_one
    have hc : Nat.Coprime r (p ^ m) :=
      Nat.Coprime.pow_right m (Nat.coprime_comm.mp ((hp.coprime_iff_not_dvd).mpr hr))
    refine ⟨e, (r : ZMod (p ^ m)), ?_, ?_⟩
    · have := (ZMod.unitOfCoprime r hc).isUnit
      rwa [ZMod.coe_unitOfCoprime] at this
    · rw [← ZMod.natCast_zmod_val z, hre]; push_cast; ring

lemma reduce (hp : p.Prime) (j : Nat) (c : ZMod (p ^ m)) :
    ∃ t : ZMod (p ^ m), c = ((c.val % p ^ j : Nat) : ZMod (p ^ m)) +
      (p : ZMod (p ^ m)) ^ j * t := by
  haveI : NeZero (p ^ m) := ⟨pow_ne_zero _ hp.ne_zero⟩
  refine ⟨((c.val / p ^ j : Nat) : ZMod (p ^ m)), ?_⟩
  conv_lhs => rw [← ZMod.natCast_zmod_val c, ← Nat.mod_add_div c.val (p ^ j)]
  push_cast; ring

lemma nat_eq_of (hp : p.Prime) {j : Nat} (hj : j ≤ m) {a a' : Nat} (ha : a < p ^ j)
    (ha' : a' < p ^ j)
    (h : ∃ t : ZMod (p ^ m), (a : ZMod (p ^ m)) = (a' : ZMod (p ^ m)) +
      (p : ZMod (p ^ m)) ^ j * t) : a = a' := by
  obtain ⟨t, ht⟩ := h
  have hd : p ^ j ∣ p ^ m := pow_dvd_pow p hj
  have := congrArg (ZMod.castHom hd (ZMod (p ^ j))) ht
  simp only [map_add, map_mul, map_pow, map_natCast] at this
  rw [← (Nat.cast_pow (α := ZMod (p ^ j)) p j), ZMod.natCast_self, zero_mul, add_zero,
    ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt ha'] at this
  exact this

lemma p_mul_ne_one (hp : p.Prime) (hm : 1 ≤ m) (y : ZMod (p ^ m)) :
    (p : ZMod (p ^ m)) * y ≠ 1 := by
  intro h
  haveI : Fact p.Prime := ⟨hp⟩
  have hd : p ∣ p ^ m := dvd_pow_self p (by omega)
  have := congrArg (ZMod.castHom hd (ZMod p)) h
  simp only [map_mul, map_natCast, ZMod.natCast_self, zero_mul, map_one] at this
  exact zero_ne_one this

/-- The submodule `{v | v i1 ≡ c * v i0 (mod p^j)}`. -/
def Wd (p m : Nat) (i0 i1 : Fin 2) (j : Nat) (c : ZMod (p ^ m)) :
    Submodule (ZMod (p ^ m)) (Fin 2 → ZMod (p ^ m)) where
  carrier := {v | ∃ t, v i1 = c * v i0 + (p : ZMod (p ^ m)) ^ j * t}
  add_mem' := by
    rintro a b ⟨t, ht⟩ ⟨s, hs⟩
    exact ⟨t + s, by simp only [Pi.add_apply, ht, hs]; ring⟩
  zero_mem' := ⟨0, by simp⟩
  smul_mem' := by
    rintro r a ⟨t, ht⟩
    exact ⟨r * t, by simp only [Pi.smul_apply, smul_eq_mul, ht]; ring⟩

lemma mem_Wd {i0 i1 : Fin 2} {j : Nat} {c : ZMod (p ^ m)} {v : Fin 2 → ZMod (p ^ m)} :
    v ∈ Wd p m i0 i1 j c ↔ ∃ t, v i1 = c * v i0 + (p : ZMod (p ^ m)) ^ j * t := Iff.rfl

lemma Wd_congr {i0 i1 : Fin 2} {j : Nat} {c c' : ZMod (p ^ m)}
    (h : ∃ s, c = c' + (p : ZMod (p ^ m)) ^ j * s) : Wd p m i0 i1 j c = Wd p m i0 i1 j c' := by
  obtain ⟨s, hs⟩ := h
  ext v
  simp only [mem_Wd]
  constructor
  · rintro ⟨t, ht⟩; exact ⟨t + s * v i0, by rw [ht, hs]; ring⟩
  · rintro ⟨t, ht⟩; exact ⟨t - s * v i0, by rw [ht, hs]; ring⟩

lemma Wd_inj (hp : p.Prime) {i0 i1 : Fin 2} (hne : i0 ≠ i1) {j j' : Nat} (hj : j ≤ m)
    (hj' : j' ≤ m) {c c' : ZMod (p ^ m)} (h : Wd p m i0 i1 j c = Wd p m i0 i1 j' c') :
    j = j' ∧ ∃ t, c = c' + (p : ZMod (p ^ m)) ^ j * t := by
  have hs : ∀ (k : Nat) (d : ZMod (p ^ m)),
      Pi.single i1 ((p : ZMod (p ^ m)) ^ k) ∈ Wd p m i0 i1 k d := by
    intro k d
    exact ⟨1, by simp [Pi.single_eq_of_ne hne]⟩
  have h1 := hs j c
  rw [h] at h1
  obtain ⟨t1, ht1⟩ := h1
  simp only [Pi.single_eq_same, Pi.single_eq_of_ne hne, mul_zero, zero_add] at ht1
  have h2 := hs j' c'
  rw [← h] at h2
  obtain ⟨t2, ht2⟩ := h2
  simp only [Pi.single_eq_same, Pi.single_eq_of_ne hne, mul_zero, zero_add] at ht2
  have e1 := pow_le_of hp hj' ⟨t1, ht1⟩
  have e2 := pow_le_of hp hj ⟨t2, ht2⟩
  have hjj : j = j' := le_antisymm e2 e1
  refine ⟨hjj, ?_⟩
  subst hjj
  let x : Fin 2 → ZMod (p ^ m) := fun k => if k = i0 then 1 else c
  have hx : x ∈ Wd p m i0 i1 j c := ⟨0, by simp [x, Ne.symm hne]⟩
  rw [h] at hx
  obtain ⟨t, ht⟩ := hx
  simp only [x, if_neg (Ne.symm hne), if_pos rfl, mul_one] at ht
  exact ⟨t, ht⟩

lemma Wd_surj (hp : p.Prime) {i0 i1 : Fin 2} (hne : i0 ≠ i1)
    (hcov : ∀ k : Fin 2, k = i0 ∨ k = i1)
    (W : Submodule (ZMod (p ^ m)) (Fin 2 → ZMod (p ^ m))) (x : Fin 2 → ZMod (p ^ m))
    (hx : x ∈ W) (hx0 : x i0 = 1) : ∃ j ≤ m, W = Wd p m i0 i1 j (x i1) := by
  classical
  have hex : ∃ j, Pi.single i1 ((p : ZMod (p ^ m)) ^ j) ∈ W :=
    ⟨m, by rw [pM_zero, Pi.single_zero]; exact W.zero_mem⟩
  refine ⟨Nat.find hex, Nat.find_min' hex (by rw [pM_zero, Pi.single_zero]; exact W.zero_mem),
    le_antisymm ?_ ?_⟩
  · intro v hv
    let z := v i1 - v i0 * x i1
    have hz : Pi.single i1 z ∈ W := by
      have : Pi.single i1 z = v - v i0 • x := by
        funext k
        rcases hcov k with rfl | rfl
        · simp [Pi.single_eq_of_ne hne, hx0]
        · simp [z, mul_comm]
      rw [this]
      exact W.sub_mem hv (W.smul_mem _ hx)
    obtain ⟨e, u, hu, hzu⟩ := factor hp z
    have he : Pi.single i1 ((p : ZMod (p ^ m)) ^ e) ∈ W := by
      have : Pi.single i1 ((p : ZMod (p ^ m)) ^ e) = u⁻¹ • Pi.single i1 z := by
        funext k
        have h' := ZMod.inv_mul_of_unit u hu
        rcases hcov k with rfl | rfl
        · simp [Pi.single_eq_of_ne hne]
        · simp only [Pi.single_eq_same, Pi.smul_apply, smul_eq_mul, hzu]
          linear_combination (-(p : ZMod (p ^ m)) ^ e) * h'
      rw [this]; exact W.smul_mem _ hz
    have hle := Nat.find_min' hex he
    refine ⟨(p : ZMod (p ^ m)) ^ (e - Nat.find hex) * u, ?_⟩
    have hpe : (p : ZMod (p ^ m)) ^ e =
        (p : ZMod (p ^ m)) ^ (Nat.find hex) * (p : ZMod (p ^ m)) ^ (e - Nat.find hex) := by
      rw [← pow_add, Nat.add_sub_cancel' hle]
    have hz' : v i1 - v i0 * x i1 = (p : ZMod (p ^ m)) ^ e * u := hzu
    rw [hpe] at hz'
    linear_combination hz'
  · rintro v ⟨t, ht⟩
    have : v = v i0 • x + t • Pi.single i1 ((p : ZMod (p ^ m)) ^ Nat.find hex) := by
      funext k
      rcases hcov k with rfl | rfl
      · simp [Pi.single_eq_of_ne hne, hx0]
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, ht]; ring
    rw [this]
    exact W.add_mem (W.smul_mem _ hx) (W.smul_mem _ (Nat.find_spec hex))

/-- The parameter type. -/
abbrev Param (p m : Nat) : Type :=
  (Σ j : Fin (m + 1), Fin (p ^ (j : Nat))) ⊕ (Σ j : Fin m, Fin (p ^ (j : Nat)))

def toSub (p m : Nat) : Param p m → Submodule (ZMod (p ^ m)) (Fin 2 → ZMod (p ^ m))
  | Sum.inl ⟨j, a⟩ => Wd p m 0 1 j ((a : Nat) : ZMod (p ^ m))
  | Sum.inr ⟨j, b⟩ => Wd p m 1 0 (j + 1) ((p * (b : Nat) : Nat) : ZMod (p ^ m))

lemma toSub_prim (x : Param p m) : IsPrimitiveSubmodule (toSub p m x) := by
  rcases x with ⟨j, a⟩ | ⟨j, b⟩
  · refine ⟨fun k => if k = 0 then 1 else ((a : Nat) : ZMod (p ^ m)), ⟨0, by simp⟩, 0, ?_⟩
    simp
  · refine ⟨fun k => if k = 1 then 1 else ((p * (b : Nat) : Nat) : ZMod (p ^ m)),
      ⟨0, by simp⟩, 1, ?_⟩
    simp

lemma not_mem_type2 (hp : p.Prime) (hm : 1 ≤ m) {j : Nat} {c : ZMod (p ^ m)}
    (hc : ∃ y, c = (p : ZMod (p ^ m)) * y) (v : Fin 2 → ZMod (p ^ m))
    (hv : v ∈ Wd p m 1 0 (j + 1) c) : ¬ IsUnit (v 0) := by
  obtain ⟨t, ht⟩ := hv
  obtain ⟨y, rfl⟩ := hc
  rintro ⟨u, hu⟩
  apply p_mul_ne_one hp hm (((y * v 1) + (p : ZMod (p ^ m)) ^ j * t) * (u⁻¹ : (ZMod (p ^ m))ˣ))
  have h1 : (u : ZMod (p ^ m)) * (u⁻¹ : (ZMod (p ^ m))ˣ) = 1 := Units.mul_inv u
  rw [hu, ht] at h1
  rw [← h1]; ring

lemma toSub_inj (hp : p.Prime) (hm : 1 ≤ m) : Function.Injective (toSub p m) := by
  rintro (⟨j, a⟩ | ⟨j, b⟩) (⟨j', a'⟩ | ⟨j', b'⟩) h
  · simp only [toSub] at h
    obtain ⟨hj, hc⟩ := Wd_inj hp (by decide) (by omega) (by omega) h
    have hj2 : j = j' := Fin.ext hj
    subst hj2
    have := nat_eq_of hp (by omega) a.isLt a'.isLt hc
    have ha : a = a' := Fin.ext this
    subst ha; rfl
  · exfalso
    simp only [toSub] at h
    have hx : (fun k : Fin 2 => if k = 0 then (1 : ZMod (p ^ m)) else ((a : Nat) : ZMod (p ^ m)))
        ∈ Wd p m 0 1 j ((a : Nat) : ZMod (p ^ m)) := ⟨0, by simp⟩
    rw [h] at hx
    exact not_mem_type2 hp hm ⟨(b' : ZMod (p ^ m)), by push_cast; ring⟩ _ hx (by simp)
  · exfalso
    simp only [toSub] at h
    have hx : (fun k : Fin 2 => if k = 0 then (1 : ZMod (p ^ m)) else ((a' : Nat) : ZMod (p ^ m)))
        ∈ Wd p m 0 1 j' ((a' : Nat) : ZMod (p ^ m)) := ⟨0, by simp⟩
    rw [← h] at hx
    exact not_mem_type2 hp hm ⟨(b : ZMod (p ^ m)), by push_cast; ring⟩ _ hx (by simp)
  · simp only [toSub] at h
    obtain ⟨hj, hc⟩ := Wd_inj hp (by decide) (by omega) (by omega) h
    have hj2 : j = j' := Fin.ext (by omega)
    subst hj2
    have hb : p * (b : Nat) < p ^ ((j : Nat) + 1) := by
      rw [pow_succ, mul_comm]; exact Nat.mul_lt_mul_of_pos_right b.isLt hp.pos
    have hb' : p * (b' : Nat) < p ^ ((j : Nat) + 1) := by
      rw [pow_succ, mul_comm]; exact Nat.mul_lt_mul_of_pos_right b'.isLt hp.pos
    have := nat_eq_of hp (by omega) hb hb' hc
    have hbb : b = b' := Fin.ext (Nat.eq_of_mul_eq_mul_left hp.pos this)
    subst hbb; rfl

lemma toSub_surj (hp : p.Prime) (hm : 1 ≤ m)
    (W : Submodule (ZMod (p ^ m)) (Fin 2 → ZMod (p ^ m))) (hW : IsPrimitiveSubmodule W) :
    ∃ x, toSub p m x = W := by
  haveI : NeZero (p ^ m) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hcov01 : ∀ k : Fin 2, k = 0 ∨ k = 1 := by decide
  have hcov10 : ∀ k : Fin 2, k = 1 ∨ k = 0 := by decide
  by_cases hA : ∃ v ∈ W, IsUnit (v 0)
  · obtain ⟨v, hv, hu⟩ := hA
    obtain ⟨j, hj, hWj⟩ := Wd_surj hp (by decide) hcov01 W ((v 0)⁻¹ • v) (W.smul_mem _ hv)
      (by simp [ZMod.inv_mul_of_unit _ hu])
    obtain ⟨t, ht⟩ := reduce hp j (((v 0)⁻¹ • v) 1)
    refine ⟨Sum.inl ⟨⟨j, by omega⟩, ⟨(((v 0)⁻¹ • v) 1).val % p ^ j,
      Nat.mod_lt _ (pow_pos hp.pos j)⟩⟩, ?_⟩
    rw [hWj]
    simp only [toSub]
    exact (Wd_congr ⟨t, ht⟩).symm
  · push Not at hA
    obtain ⟨v, hv, i, hi⟩ := hW
    have hi1 : i = 1 := by
      rcases hcov01 i with rfl | rfl
      · exact absurd hi (hA v hv)
      · rfl
    subst hi1
    obtain ⟨j, hj, hWj⟩ := Wd_surj hp (by decide) hcov10 W ((v 1)⁻¹ • v) (W.smul_mem _ hv)
      (by simp [ZMod.inv_mul_of_unit _ hi])
    have hj0 : j ≠ 0 := by
      intro hj0
      subst hj0
      apply hA (Pi.single 0 1) _ (by simp)
      rw [hWj]
      exact ⟨1, by simp⟩
    obtain ⟨j0, rfl⟩ : ∃ j0, j = j0 + 1 := ⟨j - 1, by omega⟩
    set c := ((v 1)⁻¹ • v) 0 with hcdef
    have hcnu : ¬ IsUnit c := hA _ (W.smul_mem _ hv)
    have hpc : p ∣ c.val := by
      by_contra hn; exact hcnu (isUnit_of_not_dvd hp hn)
    have hpr : p ∣ c.val % p ^ (j0 + 1) :=
      (Nat.dvd_mod_iff (dvd_pow_self p (by omega))).mpr hpc
    obtain ⟨b, hb⟩ := hpr
    have hblt : b < p ^ j0 := by
      have : c.val % p ^ (j0 + 1) < p ^ (j0 + 1) := Nat.mod_lt _ (pow_pos hp.pos _)
      rw [hb, pow_succ, mul_comm] at this
      exact Nat.lt_of_mul_lt_mul_right this
    obtain ⟨t, ht⟩ := reduce hp (j0 + 1) c
    refine ⟨Sum.inr ⟨⟨j0, by omega⟩, ⟨b, hblt⟩⟩, ?_⟩
    rw [hWj]
    simp only [toSub]
    rw [hb] at ht
    exact (Wd_congr ⟨t, ht⟩).symm

lemma count_formula (hp : p.Prime) (hm : 1 ≤ m) :
    fixedPointCount p m = ∑ j ∈ Finset.range (m + 1), p ^ j + ∑ j ∈ Finset.range m, p ^ j := by
  let F : Param p m → { W : Submodule (ZMod (p ^ m)) (Fin 2 → ZMod (p ^ m)) //
      IsPrimitiveSubmodule W } := fun x => ⟨toSub p m x, toSub_prim x⟩
  have hF : Function.Bijective F := by
    refine ⟨fun x y h => toSub_inj hp hm (congrArg Subtype.val h), fun W => ?_⟩
    obtain ⟨x, hx⟩ := toSub_surj hp hm W.1 W.2
    exact ⟨x, Subtype.ext hx⟩
  rw [fixedPointCount, ← Nat.card_congr (Equiv.ofBijective F hF), Nat.card_eq_fintype_card,
    Fintype.card_sum, Fintype.card_sigma, Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun j => p ^ j), Fin.sum_univ_eq_sum_range (fun j => p ^ j)]

lemma sum_identity (p m : Nat) :
    ∑ j ∈ Finset.range (m + 1), p ^ j + ∑ j ∈ Finset.range m, p ^ j =
      1 + ∑ k ∈ Finset.range m, (p + 1) * p ^ k := by
  induction m with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ (fun j => p ^ j) (n + 1), Finset.sum_range_succ (fun j => p ^ j) n,
      Finset.sum_range_succ (fun k => (p + 1) * p ^ k) n, pow_succ]
    rw [Finset.sum_range_succ (fun j => p ^ j) n] at ih
    zify at ih ⊢
    linear_combination ih

lemma S_identity (p m : Nat) (hp : 1 ≤ p) :
    (p - 1) * ∑ k ∈ Finset.range m, (p + 1) * p ^ k + (p + 1) = (p + 1) * p ^ m := by
  induction m with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, pow_succ]
    obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
    simp only [Nat.add_sub_cancel] at ih ⊢
    nlinarith [ih]

end

end X187w3B

open X187w3B OMA.S_mo_323669 in
theorem OMA.solution : type_of% @OMA.S_mo_323669.main := by
  have part2 : ∀ (p m : Nat), Nat.Prime p → 1 ≤ m →
      fixedPointCount p m = 1 + ∑ k ∈ Finset.range m, (p + 1) * p ^ k ∧
      (p - 1) * fixedPointCount p m = p ^ (m + 1) + p ^ m - 2 ∧
      p ^ m < fixedPointCount p m ∧
      fixedPointCount p m ≤ 3 * p ^ m := by
    intro p m hp hm
    have hN : fixedPointCount p m = 1 + ∑ k ∈ Finset.range m, (p + 1) * p ^ k := by
      rw [count_formula hp hm, sum_identity]
    have hS := S_identity p m hp.one_lt.le
    have hp2 := hp.two_le
    have hX : p ≤ p ^ m := by
      calc p = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ m := Nat.pow_le_pow_right hp.pos hm
    refine ⟨hN, ?_, ?_, ?_⟩ <;> rw [hN] <;>
      generalize ∑ k ∈ Finset.range m, (p + 1) * p ^ k = S at hS ⊢ <;>
      generalize hXd : p ^ m = X at hS hX ⊢
    · rw [pow_succ, hXd]
      obtain ⟨q, rfl⟩ : ∃ q, p = q + 2 := ⟨p - 2, by omega⟩
      have : (q + 2 - 1) = q + 1 := by omega
      rw [this] at hS ⊢
      have h1 : 2 ≤ X * (q + 2) + X := by nlinarith
      zify [h1] at hS ⊢
      push_cast at hS ⊢
      linear_combination hS
    · obtain ⟨q, rfl⟩ : ∃ q, p = q + 2 := ⟨p - 2, by omega⟩
      have : (q + 2 - 1) = q + 1 := by omega
      rw [this] at hS
      nlinarith
    · obtain ⟨q, rfl⟩ : ∃ q, p = q + 2 := ⟨p - 2, by omega⟩
      have : (q + 2 - 1) = q + 1 := by omega
      rw [this] at hS
      nlinarith
  refine ⟨fun n p m M hp _ hm _ W hW => part1 n p m M hm W hW, part2, ?_⟩
  intro m hm
  obtain ⟨-, h2, -, -⟩ := part2 2 m Nat.prime_two hm
  rw [pow_succ] at h2
  omega
