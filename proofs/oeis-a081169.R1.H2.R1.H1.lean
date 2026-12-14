import OMAReductions.R_oeis_a081169_R1_H2_R1

/-!
The reduction by @EtienneLefranc identifies the residue classes to check.
Each halving uses one ordinary step at an even value and two at an odd value.
For an input `2^s * q + r`, the first `s` halvings give an affine expression in `q`.
A finite check chooses a prefix of at most 13 halvings that decreases each listed class.
-/

namespace A081169Descent

open OMA.S_oeis_a081169

private theorem evenStep (u r : ℕ) (hr : r % 2 = 0) :
    tmap (2 * u + r) = u + r / 2 := by
  rw [tmap, if_pos (by omega)]
  omega

private theorem oddStep (u r : ℕ) (hr : r % 2 ≠ 0) :
    tmap (tmap (2 * u + r)) = 3 * u + (3 * r - 1) / 2 := by
  have h : tmap (2 * u + r) = 2 * (3 * u) + (3 * r - 1) := by
    rw [tmap, if_neg (by omega)]
    omega
  rw [h, evenStep _ _ (by omega)]

private structure Certificate where
  slope : ℕ
  offset : ℕ
  steps : ℕ

private def certificate : ℕ → ℕ → Certificate
  | 0, r => ⟨1, r, 0⟩
  | s + 1, r =>
    if r % 2 = 0 then
      let tail := certificate s (r / 2)
      { tail with steps := tail.steps + 1 }
    else
      let tail := certificate s ((3 * r - 1) / 2)
      ⟨tail.slope * 3, tail.offset, tail.steps + 2⟩

private theorem iterateCertificate (s q r : ℕ) :
    (tmap^[(certificate s r).steps]) (2 ^ s * q + r) =
      (certificate s r).slope * q + (certificate s r).offset := by
  induction s generalizing q r with
  | zero => simp [certificate]
  | succ s ih =>
    have hpow : (2 : ℕ) ^ (s + 1) * q + r = 2 * (2 ^ s * q) + r := by
      rw [pow_succ]
      ac_rfl
    by_cases he : r % 2 = 0
    · simp only [certificate, if_pos he, Function.iterate_add_apply, Function.iterate_one]
      rw [hpow, evenStep _ _ he]
      exact ih q (r / 2)
    · simp only [certificate, if_neg he, Function.iterate_add_apply]
      rw [hpow, show (tmap^[2]) (2 * (2 ^ s * q) + r) =
          tmap (tmap (2 * (2 ^ s * q) + r)) by rfl, oddStep _ _ he]
      rw [show 3 * (2 ^ s * q) = 2 ^ s * (3 * q) by ac_rfl,
        ih (3 * q) ((3 * r - 1) / 2)]
      ac_rfl

private def residues : List ℕ :=
  [49, 89, 101, 345, 561, 601, 817, 1073, 1113, 1121, 1125, 1377, 1585, 1625, 1633,
    1857, 1893, 2097, 2145, 2149, 2393, 2405, 2649, 2661, 2865, 2917, 3121, 3161,
    3169, 3173, 3633, 3673, 3685, 3941, 4145, 4197, 4697, 4709, 5169, 5217, 5221,
    5721, 5953, 5989, 6193, 6209, 6245, 6465, 6489, 6745, 6757, 6961, 6977, 7001,
    7217, 7257, 7269, 7473, 7513, 7729, 7769, 7985, 8001]

private theorem residueCheck : residues.all (fun r => (List.range 14).any fun s =>
    decide ((certificate s r).slope * 2 ^ (13 - s) ≤ 8192 ∧ (certificate s r).offset < r)) =
    true := by
  decide +kernel

private theorem descend (y : ℕ) (hr : y % 8192 ∈ residues) : ∃ k : ℕ, (tmap^[k]) y < y := by
  let r := y % 8192
  let q := y / 8192
  change r ∈ residues at hr
  obtain ⟨s, hs, hcheck⟩ := List.any_eq_true.mp (List.all_eq_true.mp residueCheck r hr)
  have hle : s ≤ 13 := by
    have hlt := List.mem_range.mp hs
    omega
  have hsplit : 8192 * q + r = y := Nat.div_add_mod y 8192
  have hpower : (2 : ℕ) ^ s * 2 ^ (13 - s) = 8192 := by
    rw [← pow_add, show s + (13 - s) = 13 by omega]
    rfl
  have hbounds := of_decide_eq_true hcheck
  refine ⟨(certificate s r).steps, ?_⟩
  calc
    (tmap^[(certificate s r).steps]) y =
        (tmap^[(certificate s r).steps]) (2 ^ s * (2 ^ (13 - s) * q) + r) := by
      rw [← mul_assoc, hpower, hsplit]
    _ = (certificate s r).slope * (2 ^ (13 - s) * q) + (certificate s r).offset :=
      iterateCertificate s _ r
    _ < 8192 * q + r := by
      rw [← mul_assoc]
      exact Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right q hbounds.1) hbounds.2
    _ = y := hsplit

end A081169Descent

theorem OMA.solution : OMA.R_oeis_a081169_R1_H2_R1.H1 := by
  intro y _ _ _ hr
  exact A081169Descent.descend y hr
