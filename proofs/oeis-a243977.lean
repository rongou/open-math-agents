import OMAStatements.S_oeis_a243977
namespace OMA.S_oeis_a243977
theorem rsh (m : ℕ) : repunit (m + 1) = repunit m + 10 ^ m := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [repunit] at *; rw [pow_succ]; linarith
theorem rdl (m d : ℕ) (hd : d < 10) : d * repunit m < 10 ^ m := by
  induction m with
  | zero => simp [repunit]
  | succ m ih =>
    rw [repunit, Nat.mul_add, Nat.mul_one, pow_succ]
    have hs : d * (10 * repunit m) = 10 * (d * repunit m) := by ring
    rw [hs]
    omega
theorem amu (m x q : ℕ) : x + m * q ≡ x [MOD m] := by
  rw [Nat.add_comm]
  exact Nat.ModEq.modulus_mul_add
theorem pli (M u j : ℕ) :
    ∃ t : ℕ, (1 + u * M) ^ j = 1 + j * u * M + (M * M) * t := by
  induction j with
  | zero => exact ⟨0, by simp⟩
  | succ j ih =>
    obtain ⟨t, ht⟩ := ih
    refine ⟨t + j * u * u + M * t * u, ?_⟩
    rw [pow_succ, ht]
    ring
theorem lpe {b p c M : ℕ} (h100 : 100 ∣ M)
    (hp : ∃ t : ℕ, b ^ p = 1 + (c + 10 * t) * M) :
    ∃ t : ℕ, b ^ (p * 10) = 1 + (c + 10 * t) * (M * 10) := by
  obtain ⟨w, rfl⟩ := h100
  obtain ⟨t, ht⟩ := hp
  obtain ⟨u, hu⟩ := pli (100 * w) (c + 10 * t) 10
  refine ⟨t + w * u, ?_⟩
  rw [pow_mul, ht, hu]
  ring
theorem lsu {b k p d c inv M R : ℕ} (hk0 : 0 < k) (h10 : 10 ∣ M)
    (hl : b ^ k ≡ d [MOD 10]) (hk : b ^ k ≡ d * R [MOD M]) (hR : d * R < M)
    (hp : ∃ t : ℕ, b ^ p = 1 + (c + 10 * t) * M) (hi : c * d * inv ≡ 1 [MOD 10]) :
    ∃ k' : ℕ, 0 < k' ∧ b ^ k' ≡ d * (R + M) [MOD M * 10] := by
  let q := b ^ k / M
  let j := inv * (d + (10 - q % 10))
  have hq : b ^ k = d * R + M * q := by
    rw [← Nat.mod_eq_of_modEq hk hR]
    exact (Nat.mod_add_div _ _).symm
  have hqj : q + j * c * d ≡ d [MOD 10] := by
    calc
      q + j * c * d ≡ q + (d + (10 - q % 10)) [MOD 10] := by
        dsimp [j]
        convert (hi.mul_right (d + (10 - q % 10))).add_left q using 1 <;> ring
      _ ≡ d [MOD 10] := by
        change (q + (d + (10 - q % 10))) % 10 = d % 10
        omega
  have hpm : b ^ p ≡ 1 + c * M [MOD M * 10] := by
    obtain ⟨t, ht⟩ := hp
    rw [ht]
    convert amu (M * 10) (1 + c * M) t using 1
    ring
  have hli : (1 + c * M) ^ j ≡ 1 + j * c * M [MOD M * 10] := by
    obtain ⟨t, ht⟩ := pli M c j
    rw [ht]
    apply Nat.ModEq.of_dvd _ (amu (M * M) (1 + j * c * M) t)
    obtain ⟨w, hw⟩ := h10
    exact ⟨w, by rw [hw]; ring⟩
  refine ⟨k + j * p, by omega, ?_⟩
  calc
    b ^ (k + j * p) = b ^ k * (b ^ p) ^ j := by rw [Nat.mul_comm j p, pow_add, pow_mul]
    _ ≡ b ^ k * (1 + j * c * M) [MOD M * 10] :=
      ((hpm.pow j).trans hli).mul_left (b ^ k)
    _ = b ^ k + (b ^ k * (j * c)) * M := by ring
    _ ≡ b ^ k + (d * (j * c)) * M [MOD M * 10] := by
      simpa only [Nat.mul_comm 10 M] using
        ((hl.mul_right (j * c)).mul_right' M).add_left (b ^ k)
    _ = d * R + (q + j * c * d) * M := by rw [hq]; ring
    _ ≡ d * R + d * M [MOD M * 10] := by
      simpa only [Nat.mul_comm 10 M] using (hqj.mul_right' M).add_left (d * R)
    _ = d * (R + M) := by ring
theorem rfs {b d c inv k p : ℕ} (hk0 : 0 < k) (hd : d < 10)
    (hk : b ^ k ≡ d * repunit 4 [MOD 10 ^ 4])
    (hp : b ^ p % 100000 = 1 + c * 10000)
    (hi : c * d * inv ≡ 1 [MOD 10]) :
    ∀ r : ℕ, ∃ k' p' : ℕ, 0 < k' ∧
      (b ^ k' ≡ d * repunit (r + 4) [MOD 10 ^ (r + 4)]) ∧
      ∃ t : ℕ, b ^ p' = 1 + (c + 10 * t) * 10 ^ (r + 4) := by
  intro r
  induction r with
  | zero =>
    refine ⟨k, p, hk0, hk, b ^ p / 100000, ?_⟩
    calc
      b ^ p = b ^ p % 100000 + 100000 * (b ^ p / 100000) :=
        (Nat.mod_add_div _ _).symm
      _ = 1 + (c + 10 * (b ^ p / 100000)) * 10 ^ (0 + 4) := by rw [hp]; ring
  | succ r ih =>
    obtain ⟨k', p', hk1, hk', hp'⟩ := ih
    have h100 : 100 ∣ 10 ^ (r + 4) := by
      rw [pow_add]
      exact ⟨10 ^ r * 100, by ring⟩
    have h10 : 10 ∣ 10 ^ (r + 4) := (show 10 ∣ 100 by decide).trans h100
    have hl : b ^ k' ≡ d [MOD 10] := by
      apply (hk'.of_dvd h10).trans
      have hb : d * repunit (r + 4) = d + 10 * (d * repunit (r + 3)) := by
        rw [show r + 4 = (r + 3) + 1 by omega, repunit]
        ring
      rw [hb]
      exact amu 10 d (d * repunit (r + 3))
    obtain ⟨k'', hq0, hk''⟩ :=
      lsu hk1 h10 hl hk' (rdl (r + 4) d hd) hp' hi
    refine ⟨k'', p' * 10, hq0, ?_, ?_⟩
    · simpa only [show r.succ + 4 = (r + 4) + 1 by omega, rsh, pow_succ]
        using hk''
    · simpa only [show r.succ + 4 = (r + 4) + 1 by omega, pow_succ]
        using lpe h100 hp'
theorem spe (b j : ℕ) :
    b ^ (25 * j) % 100000 = (b ^ 25 % 100000) ^ j % 100000 := by
  rw [pow_mul, ← Nat.pow_mod]
theorem zos (b d c inv k j : ℕ) (hk0 : 0 < k) (hdpos : 0 < d)
    (hd : d < 10) (hk : b ^ k ≡ d * repunit 4 [MOD 10 ^ 4])
    (hp : (b ^ 25 % 100000) ^ j % 100000 = 1 + c * 10000) (hi : c * d * inv ≡ 1 [MOD 10]) :
    a b = 0 := by
  apply Nat.sSup_of_not_bddAbove
  rintro ⟨B, hB⟩
  obtain ⟨k', _, hk1, hk', _⟩ := rfs hk0 hd hk ((spe b j).trans hp) hi B
  have hr := Nat.mod_eq_of_modEq hk' (rdl (B + 4) d hd)
  have hle2 : 10 ^ ((B + 4) - 1) ≤ b ^ k' := by
    have hle : 10 ^ (B + 3) ≤ d * repunit (B + 4) := by
      rw [rsh, Nat.mul_add]; exact le_add_left (Nat.le_mul_of_pos_left _ hdpos)
    rw [show B + 4 - 1 = B + 3 by omega]
    exact hle.trans (hr ▸ Nat.mod_le _ _)
  have := hB ⟨by omega, k', d, hk1, hd, hle2, hr⟩
  omega
end OMA.S_oeis_a243977
open OMA.S_oeis_a243977 in
theorem OMA.solution : type_of% @OMA.S_oeis_a243977.main := by
  refine ⟨zos 53 3 1 7 29 20 ?_ ?_ ?_ ?_ ?_ ?_, zos 71 1 3 7 13 10 ?_ ?_ ?_ ?_ ?_ ?_,
    zos 77 3 3 9 163 20 ?_ ?_ ?_ ?_ ?_ ?_⟩ <;> decide
