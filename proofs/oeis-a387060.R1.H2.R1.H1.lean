import OMAReductions.R_oeis_a387060_R1_H2_R1

namespace A387060Finite

private def residue (k m : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) (65536 % m) (fun _ x => x^3 % m) k

private theorem residue_eq (k m : ℕ) : residue k m = 2^(16*3^k) % m := by
  induction k with
  | zero => simp [residue]
  | succ k ih =>
    change (residue k m)^3 % m = _
    rw [ih, ← Nat.pow_mod, ← pow_mul, pow_succ (3:ℕ) k, ← Nat.mul_assoc]

private theorem fermat (p : ℕ) (hp : p.Prime) (hp2 : 2 < p) :
    2 ^ (p-1) ≡ 1 [MOD p] := by
  apply Nat.ModEq.pow_card_sub_one_eq_one hp
  exact (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide) hp2)).symm

private theorem check (k : ℕ) (hk : k ≤ 10000)
    (hr : k%60 = 21 ∨ k%60 = 33 ∨ k%60 = 45) :
    ¬ (Nat.Prime (16*3^k+1) ∧ Nat.Prime (16*3^k-1)) := by
  let divisors : List ℕ := [23, 43, 47, 59, 71, 83, 107, 109, 127, 131, 157, 167, 179, 223, 227, 229, 251, 263, 277, 283, 311, 347, 359, 397, 419, 431, 433, 439, 443, 467, 479, 499, 587, 599, 601, 643, 691, 727, 733, 739, 839, 911, 1069, 1319, 1327, 1399, 1499, 1627, 1657, 1667, 1699, 1831, 1933, 2027, 2143, 2351, 2749, 2903, 2953, 3061, 3163, 3229, 3623, 3631, 3671, 4423, 4523, 4651, 4703, 5413, 5449, 6037, 6163, 7057, 8111, 8167, 8231, 8543, 8941, 9787, 10883, 13177, 14437, 15073, 15527, 18199, 21061, 22453, 24469, 26003, 27191, 29311, 33587, 37747, 38977, 41863, 47317, 52711, 55333, 78157, 82189, 84719, 99013, 119191, 125231, 131317, 142501, 144899, 244357, 273073, 277259, 377011, 378823]
  let n (k : ℕ) := 16*3^k
  have test : ∀ i : Fin 167, ∀ r ∈ ([21,33,45] : List ℕ), let k := 60*i.val+r
      (∃ d ∈ divisors, 1<d ∧ d<n k-1 ∧ ((n k+1)%d=0 ∨ (n k-1)%d=0)) ∨
      residue k (n k+1) ≠ 1 := by
    decide +kernel
  have card : k / 60 < 167 := by omega
  have mem : k%60 ∈ ([21,33,45] : List ℕ) := by simpa using hr
  have hit := test ⟨k/60,card⟩ _ mem
  dsimp only at hit
  rw [Nat.div_add_mod] at hit
  rintro ⟨hp,hm⟩
  have hlo : 16 ≤ n k := Nat.le_mul_of_pos_right _ (by positivity)
  change (n k + 1).Prime at hp
  change (n k - 1).Prime at hm
  rcases hit with ⟨d,_,hd,hle,h|h⟩ | fail
  · have := hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero h)
    omega
  · have := hm.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero h)
    omega
  · apply fail
    rw [residue_eq]
    have h := fermat _ hp (by omega)
    change 2^(n k) % (n k+1) = 1
    simpa [Nat.ModEq, Nat.mod_eq_of_lt (show 1 < n k + 1 by omega)] using h
end A387060Finite

theorem OMA.solution : OMA.R_oeis_a387060_R1_H2_R1.H1 := A387060Finite.check
