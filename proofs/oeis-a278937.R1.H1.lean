import OMAReductions.R_oeis_a278937_R1
import Mathlib

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0b255468236cc12885629528c3dc5ada1aa75e68/reductions/oeis-a278937.R1.lean (via LTS Wiki)
-- Credit: OEIS A278937, Chai Wah Wu, and the parent reduction authors.
namespace OMA.P_A278937

private theorem pad (e d n : ℕ) (he : 0 < e) (hd : d < 10) (hn : 0 < n) :
    Nat.digits 10 (d + 10^e*n) =
      d :: (List.replicate (e-1) 0 ++ Nat.digits 10 n) := by
  have hexp : 10^e = 10 * 10^(e-1) := by
    conv_lhs => rw [show e = (e-1)+1 by omega, pow_succ']
  rw [hexp, mul_assoc, Nat.digits_add 10 (by decide) d (10^(e-1)*n) hd
    (Or.inr (by positivity))]
  rw [Nat.digits_base_pow_mul (by decide : 1 < 10) hn]

private theorem two_powers (a b : ℕ) (hab : a < b) :
    (∀ d ∈ Nat.digits 10 ((10^a+10^b)^3), d ≤ 3) ∧
      ∃ d ∈ Nat.digits 10 ((10^a+10^b)^3), d = 3 := by
  let e := b-a
  have he : 0 < e := by dsimp [e]; omega
  have hb : b = a+e := by dsimp [e]; omega
  let H := 1 + 10^e*(3 + 10^e*(3 + 10^e*1))
  have hH : 0 < H := by dsimp [H]; positivity
  have hcube : (10^a+10^b)^3 = 10^(3*a)*H := by
    rw [hb, pow_add]
    dsimp [H]
    rw [show 3*a = a*3 by omega, pow_mul]
    ring
  have hdigits : Nat.digits 10 H =
      1 :: (List.replicate (e-1) 0 ++
      3 :: (List.replicate (e-1) 0 ++
      3 :: (List.replicate (e-1) 0 ++ [1]))) := by
    dsimp only [H]
    rw [pad e 1 _ he (by decide) (by positivity),
      pad e 3 _ he (by decide) (by positivity),
      pad e 3 1 he (by decide) (by decide),
      Nat.digits_of_lt 10 1 (by decide) (by decide)]
  rw [hcube, Nat.digits_base_pow_mul (by decide : 1 < 10) hH, hdigits]
  constructor
  · intro d hd
    simp only [List.mem_append, List.mem_cons,
      List.mem_replicate] at hd
    rcases hd with ⟨_, rfl⟩ | rfl | ⟨_, rfl⟩ | rfl | ⟨_, rfl⟩ | rfl | ⟨_, rfl⟩ | rfl | hempty
    all_goals first | decide | cases hempty
  · refine ⟨3, ?_, rfl⟩
    simp

private theorem shifted_cube (j : ℕ) :
    (∀ d ∈ Nat.digits 10 ((684917*10^j)^3), d ≤ 3) ∧
      ∃ d ∈ Nat.digits 10 ((684917*10^j)^3), d = 3 := by
  have hcube : (684917*10^j)^3 = 10^(3*j)*321302302131323213 := by
    rw [mul_pow, show 3*j = j*3 by omega, pow_mul]
    norm_num <;> ring
  rw [hcube, Nat.digits_base_pow_mul (by decide : 1 < 10)
    (by decide : 0 < 321302302131323213)]
  have hsmall : (∀ d ∈ Nat.digits 10 321302302131323213, d ≤ 3) ∧
      ∃ d ∈ Nat.digits 10 321302302131323213, d = 3 := by decide +kernel
  constructor
  · intro d hd
    rcases List.mem_append.mp hd with hz | hz
    · have := List.mem_replicate.mp hz
      omega
    · exact hsmall.1 d hz
  · obtain ⟨d, hd, he⟩ := hsmall.2
    exact ⟨d, List.mem_append.mpr (Or.inr hd), he⟩

end OMA.P_A278937

theorem OMA.solution : OMA.R_oeis_a278937_R1.H1 := by
  intro k hk
  rcases hk with ⟨a,b,hab,rfl⟩ | ⟨j,rfl⟩
  · exact OMA.P_A278937.two_powers a b hab
  · exact OMA.P_A278937.shifted_cube j
