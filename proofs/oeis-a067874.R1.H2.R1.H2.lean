import OMAReductions.R_oeis_a067874_R1_H2_R1

/-!
For k=4t+3 we first filter t modulo 3·5·7·11, leaving 30 residue classes.
The remaining primes up to 101 give periodic bit masks, intersected in blocks.
The first cofactor compatible with the specified congruences is 5273095699:
the residue 67201234975139522699479183512948078667 squares to this value modulo the primorial of 101.
-/
namespace OMA.PrimorialCofactorSieve

private def width : ℕ := 262144
private def limit : ℕ := 1318273924

private def wheel : ℕ := 1155

private def offsets : List ℕ := [82, 94, 124, 157, 187, 247, 289, 292, 304, 352, 457, 502, 544, 577, 619, 649, 667, 682, 709, 754, 787, 814, 817, 919, 964, 982, 997, 1039, 1129, 1144]

/-! Each row stores a prime r, the bit mask of allowed residues i where
4*wheel*i+3 is a nonzero square mod r, the periodic tile depth, and the
inverse of 4*wheel mod r. The proof checks these data using only the kernel. -/
private def rows : List (ℕ × ℕ × ℕ × ℕ) := [
  (13, 1937, 15, 8),
  (17, 25306, 14, 4),
  (19, 162438, 14, 13),
  (23, 7706945, 14, 15),
  (29, 395637832, 14, 13),
  (31, 1648601334, 14, 1),
  (37, 8034280525, 13, 22),
  (41, 1421513074238, 13, 22),
  (43, 607279086684, 13, 34),
  (47, 93422016433555, 13, 37),
  (53, 8293155428109504, 13, 6),
  (59, 182806072295186715, 13, 23),
  (61, 1242546273578329003, 13, 19),
  (67, 123616213745039543460, 12, 22),
  (71, 820185985228763384715, 12, 57),
  (73, 5585472527778924214179, 12, 7),
  (79, 359730134589567317359832, 12, 52),
  (83, 8579062563632254671833445, 12, 80),
  (89, 312465103725635405670996682, 12, 11),
  (97, 58777229784999627993350096155, 12, 35),
  (101, 546087446473238133882288199878, 12, 66)]

private def tile (p mask : ℕ) : ℕ → ℕ
  | 0 => mask
  | l + 1 =>
    let v := tile p mask l
    v ||| (v <<< (p * 2 ^ l))

private theorem tile_contains {p mask i l : ℕ}
    (hi : i < p * 2 ^ l) (hv : mask.testBit (i % p) = true) :
    (tile p mask l).testBit i = true := by
  induction l generalizing i with
  | zero =>
    simp only [pow_zero, mul_one] at hi
    simpa [tile, Nat.mod_eq_of_lt hi] using hv
  | succ l ih =>
    rw [tile, Nat.testBit_or, Bool.or_eq_true]
    by_cases h : i < p * 2 ^ l
    · exact Or.inl (ih h hv)
    · right
      rw [Nat.testBit_shiftLeft, Bool.and_eq_true]
      refine ⟨decide_eq_true (by omega), ih ?_ ?_⟩
      · rw [pow_succ, ← Nat.mul_assoc] at hi
        omega
      · have heq : i = (i - p * 2 ^ l) + p * 2 ^ l := by omega
        rwa [heq, Nat.add_mul_mod_self_left] at hv

set_option maxRecDepth 8192 in
private theorem wheel_contains {t x : ℕ} (hc : (4*t+3).Coprime (primorial 101))
    (hs : x ^ 2 ≡ 4*t+3 [MOD primorial 101]) : t % wheel ∈ offsets := by
  have hd : wheel ∣ primorial 101 := by decide +kernel
  have hw : 0 < wheel := by decide
  have he : (x%wheel)^2 ≡ 4*t+3 [MOD wheel] :=
    ((Nat.mod_modEq x wheel).pow 2).trans (hs.of_dvd hd)
  have hc' : (4*t+3).Coprime wheel := hc.coprime_dvd_right hd
  have hres : ((x%wheel)^2 % wheel).Coprime wheel := by
    have eq := he
    change _ % wheel = _ % wheel at eq
    rw [eq]
    exact (Nat.mod_modEq _ wheel).gcd_eq.trans hc'.gcd_eq_one
  have decode : ((((x%wheel)^2+(wheel-3))*289) % wheel) = t % wheel := by
    calc
      _ = ((((4*t+3)+(wheel-3))*289) % wheel) := (he.add_right _).mul_right _
      _ = ((t*(4*289)+wheel*289) % wheel) := by
        congr 1
        rw [show wheel-3 = 1152 by decide]
        unfold wheel
        ring
      _ = t % wheel := by
        rw [Nat.add_mul_mod_self_left]
        exact ((show 4*289 ≡ 1 [MOD wheel] by decide).mul_left t).trans (by simp [Nat.ModEq])
  have table : (List.range wheel).all (fun a =>
      decide ((a^2 % wheel).Coprime wheel →
        (((a^2 + (wheel-3))*289) % wheel) ∈ offsets)) = true := by decide +kernel
  exact decode ▸ (of_decide_eq_true (List.all_eq_true.mp table _ (List.mem_range.mpr (Nat.mod_lt _ hw))) hres)

private def admissible (data : ℕ × ℕ × ℕ × ℕ) : Bool :=
  let (r, mask, l, inv) := data
  decide (3 ≤ r ∧ r.Prime ∧ r ≤ 101 ∧ (4*wheel*inv) % r = 1 % r ∧ width+r ≤ r*2^l) &&
    (List.range r).all fun a =>
      decide (a ≠ 0 → mask.testBit (((a^2+(r-3))*inv) % r) = true)

private def prepared : List (ℕ × ℕ × ℕ) :=
  rows.map fun data => (data.1, 4*data.2.2.2, tile data.1 data.2.1 data.2.2.1)

private theorem prepared_contains {t x h start i : ℕ} (ht : t = wheel*(start+i)+h) (hi : i < width)
    (hc : (4*t+3).Coprime (primorial 101))
    (hs : x ^ 2 ≡ 4*t+3 [MOD primorial 101])
    (valid : rows.all admissible = true) :
    ∀ z ∈ prepared, z.2.2.testBit ((start+h*z.2.1) % z.1 + i) = true := by
  intro z hz
  obtain ⟨⟨r, mask, l, inv⟩, hrow, rfl⟩ := List.mem_map.mp hz
  have v := List.all_eq_true.mp valid _ hrow
  simp only [admissible, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at v
  obtain ⟨⟨hr, hprime, h101, hinv, hw⟩, hvals⟩ := v
  have hd : r ∣ primorial 101 := hprime.dvd_primorial_iff.mpr h101
  have pos : 0 < r := by omega
  have eqr : (x % r) ^ 2 % r = (4 * t + 3) % r := by
    rw [← Nat.pow_mod]
    exact hs.of_dvd hd
  have hn : x % r ≠ 0 := by
    intro hz
    rw [hz] at eqr
    have hrk : r ∣ 4*t+3 := Nat.dvd_of_mod_eq_zero (by simpa using eqr.symm)
    have h := Nat.dvd_gcd hrk hd
    rw [hc.gcd_eq_one, Nat.dvd_one] at h
    omega
  have hinv' : 4*wheel*inv ≡ 1 [MOD r] := hinv
  have hplus : (x%r)^2+(r-3) ≡ 4*t [MOD r] := by
    calc
      _ ≡ (4*t+3)+(r-3) [MOD r] := Nat.ModEq.add_right _ eqr
      _ = 4*t+r := by omega
      _ ≡ 4*t [MOD r] := by simp [Nat.ModEq]
  have hcode : ((x%r)^2+(r-3))*inv ≡ (start + h*(4*inv))+i [MOD r] := by
    calc
      _ ≡ (4*t)*inv [MOD r] := hplus.mul_right _
      _ = (start+i)*(4*wheel*inv) + h*(4*inv) := by rw [ht]; ring
      _ ≡ (start+i)*1 + h*(4*inv) [MOD r] := (hinv'.mul_left _).add_right _
      _ = (start + h*(4*inv))+i := by ring
  have hv := hvals (x%r) (List.mem_range.mpr (Nat.mod_lt _ pos)) hn
  change _ % r = _ % r at hcode
  rw [hcode] at hv
  change (tile r mask l).testBit ((start+h*(4*inv))%r + i) = true
  apply tile_contains
  · have := Nat.mod_lt (start+h*(4*inv)) pos
    omega
  · simpa [Nat.mod_add_mod] using hv

private def intersect (acc start h : ℕ) : List (ℕ × ℕ × ℕ) → ℕ
  | [] => acc
  | z :: zs =>
    if acc = 0 then 0 else
      intersect (acc &&& (z.2.2 >>> ((start+h*z.2.1) % z.1))) start h zs

private theorem intersect_contains {acc start h i : ℕ} (ha : acc.testBit i = true)
    (zs : List (ℕ × ℕ × ℕ)) (hz : ∀ z ∈ zs, z.2.2.testBit ((start+h*z.2.1) % z.1+i) = true) :
    (intersect acc start h zs).testBit i = true := by
  induction zs generalizing acc with
  | nil => exact ha
  | cons z zs ih =>
    have hn : acc ≠ 0 := by rintro rfl; simp at ha
    rw [intersect, if_neg hn]
    apply ih
    · simp [Nat.testBit_and, Nat.testBit_shiftRight, ha, hz z List.mem_cons_self]
    · exact fun a hmem => hz a (List.mem_cons_of_mem _ hmem)

private def block (h j : ℕ) : ℕ :=
  let size := (limit + (wheel-1) - h) / wheel
  intersect (2^(min width (size - j*width)) - 1) (j*width) h prepared

private theorem block_contains {t x : ℕ} (ht : t < limit)
    (hc : (4*t+3).Coprime (primorial 101)) (hs : x^2 ≡ 4*t+3 [MOD primorial 101])
    (valid : rows.all admissible = true) : block (t%wheel) (t/wheel/width) ≠ 0 := by
  let i := t/wheel % width
  have hi : i < width := Nat.mod_lt _ (by decide)
  have he : t = wheel*(t/wheel/width*width+i)+t%wheel := by
    have h₁ := Nat.div_add_mod t wheel
    have h₂ := Nat.mod_add_div' (t/wheel) width
    change t = wheel * (_ + t/wheel % width) + _
    rw [Nat.add_comm (t/wheel/width*width), h₂, h₁]
  have hbit : (block (t%wheel) (t/wheel/width)).testBit i = true := by
    apply intersect_contains
    · simp only [Nat.testBit_two_pow_sub_one, decide_eq_true_eq, lt_min_iff]
      refine ⟨hi, ?_⟩
      dsimp [limit, wheel, width, i] at *
      omega
    · exact prepared_contains he hi hc hs valid
  rintro h
  simp [h] at hbit

private theorem valid : rows.all admissible = true := by decide +kernel

private theorem cleared :
    offsets.all (fun h => (List.range 5).all (fun j => decide (block h j = 0))) = true := by
  decide +kernel

theorem sharp_lower_bound (k : ℕ) (hm : k % 4 = 3) (hc : k.Coprime (primorial 101))
    (hs : ∃ x : ℕ, x ^ 2 ≡ k [MOD primorial 101]) : 5273095699 ≤ k := by
  obtain ⟨x, hx⟩ := hs
  by_contra! hsmall
  let t := k / 4
  have he : k = 4*t+3 := by dsimp [t]; omega
  have ht : t < limit := by dsimp [limit, t]; omega
  have hc' : (4*t+3).Coprime (primorial 101) := he ▸ hc
  have hx' : x^2 ≡ 4*t+3 [MOD primorial 101] := he ▸ hx
  apply block_contains ht hc' hx' valid
  have hstart := wheel_contains hc' hx'
  have hj : t/wheel/width < 5 := by dsimp [wheel, width, limit] at *; omega
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp cleared _ hstart) _
    (List.mem_range.mpr hj))

end OMA.PrimorialCofactorSieve

theorem OMA.solution : OMA.R_oeis_a067874_R1_H2_R1.H2 := by
  exact OMA.PrimorialCofactorSieve.sharp_lower_bound
