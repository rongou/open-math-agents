import OMAStatements.S_oeis_a212275

/-!
# Reduction of A212275 (least `k` with `4*n*k+1` prime of the form `m^2+1`)

Credit: @hafidh561

The target asks, for every `n > 0`, for a prime `p = m^2+1` with `4*n | p-1`.
Writing `t = m / (2*n)` shows that the case `c = n` of the family
`T(c) : exists t > 0, 4*c^2*t^2 + 1` is prime is enough: then `k = n*t^2` and
`m = 2*n*t` give `4*n*k+1 = m^2+1`.

`finite` below proves the claim outright for every `n <= 100` by explicit
witnesses (checked by `norm_num`, including primality of the displayed primes).
The tail is split by the parity of `c`; `H1` is the even tail and `H2` the odd
tail.  Both are strictly weaker than the target (restrictions to one residue
class) and both are used in `main`.
-/
namespace OMA.R_oeis_a212275_R1

def H1 : Prop := ∀ c : ℕ, 100 < c → c % 2 = 0 → ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * c ^ 2 * t ^ 2 + 1)

def H2 : Prop := ∀ c : ℕ, 100 < c → c % 2 = 1 → ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * c ^ 2 * t ^ 2 + 1)

lemma finite : ∀ n : ℕ, 0 < n → n ≤ 100 → ∃ k m : ℕ, 0 < k ∧ 4 * n * k + 1 = m ^ 2 + 1 ∧ Nat.Prime (4 * n * k + 1) := by
  intro n hn hn100
  have hn1 : 1 ≤ n := hn
  interval_cases n
  · refine ⟨1, 2, by norm_num, by norm_num, by norm_num⟩
  · refine ⟨2, 4, by norm_num, by norm_num, by norm_num⟩
  · refine ⟨3, 6, by norm_num, by norm_num, by norm_num⟩
  · refine ⟨16, 16, by norm_num, by norm_num, by norm_num⟩
  · refine ⟨5, 10, by norm_num, by norm_num, by norm_num⟩
  · refine ⟨24, 24, by norm_num, by norm_num, by norm_num⟩
  · refine ⟨7, 14, by norm_num, by norm_num, by norm_num⟩
  · refine ⟨8, 16, by norm_num, by norm_num, by norm_num⟩
  · refine ⟨36, 36, by norm_num, by norm_num, by norm_num⟩
  · refine ⟨10, 20, by norm_num, by norm_num, by norm_num⟩
  · refine ⟨99, 66, by norm_num, by norm_num, by norm_num⟩
  · refine ⟨12, 24, by norm_num, by norm_num, by norm_num⟩
  · refine ⟨13, 26, by norm_num, by norm_num, by norm_num⟩
  · refine ⟨56, 56, by norm_num, by norm_num, by norm_num⟩
  · refine ⟨135, 90, by norm_num, by norm_num, by norm_num⟩
  · refine ⟨400, 160, by norm_num, by norm_num, by norm_num⟩
  · refine ⟨425, 170, by norm_num, by norm_num, by norm_num⟩
  · refine ⟨18, 36, by norm_num, by norm_num, by norm_num⟩
  · refine ⟨4275, 570, by norm_num, by norm_num, by norm_num⟩
  · refine ⟨20, 40, by norm_num, by norm_num, by norm_num⟩
  · refine ⟨84, 84, by norm_num, by norm_num, by norm_num⟩
  · refine ⟨352, 176, by norm_num, by norm_num, by norm_num⟩
  · refine ⟨368, 184, by norm_num, by norm_num, by norm_num⟩
  · refine ⟨600, 240, by norm_num, by norm_num, by norm_num⟩
  · refine ⟨225, 150, by norm_num, by norm_num, by norm_num⟩
  · refine ⟨234, 156, by norm_num, by norm_num, by norm_num⟩
  · refine ⟨27, 54, by norm_num, by norm_num, by norm_num⟩
  · refine ⟨28, 56, by norm_num, by norm_num, by norm_num⟩
  · refine ⟨116, 116, by norm_num, by norm_num, by norm_num⟩
  · refine ⟨120, 120, by norm_num, by norm_num, by norm_num⟩
  · refine ⟨124, 124, by norm_num, by norm_num, by norm_num⟩
  · refine ⟨512, 256, by norm_num, by norm_num, by norm_num⟩
  · refine ⟨33, 66, by norm_num, by norm_num, by norm_num⟩
  · refine ⟨306, 204, by norm_num, by norm_num, by norm_num⟩
  · refine ⟨315, 210, by norm_num, by norm_num, by norm_num⟩
  · refine ⟨2304, 576, by norm_num, by norm_num, by norm_num⟩
  · refine ⟨37, 74, by norm_num, by norm_num, by norm_num⟩
  · refine ⟨3800, 760, by norm_num, by norm_num, by norm_num⟩
  · refine ⟨156, 156, by norm_num, by norm_num, by norm_num⟩
  · refine ⟨160, 160, by norm_num, by norm_num, by norm_num⟩
  · refine ⟨6929, 1066, by norm_num, by norm_num, by norm_num⟩
  · refine ⟨42, 84, by norm_num, by norm_num, by norm_num⟩
  · refine ⟨1075, 430, by norm_num, by norm_num, by norm_num⟩
  · refine ⟨176, 176, by norm_num, by norm_num, by norm_num⟩
  · refine ⟨45, 90, by norm_num, by norm_num, by norm_num⟩
  · refine ⟨184, 184, by norm_num, by norm_num, by norm_num⟩
  · refine ⟨47, 94, by norm_num, by norm_num, by norm_num⟩
  · refine ⟨768, 384, by norm_num, by norm_num, by norm_num⟩
  · refine ⟨1225, 490, by norm_num, by norm_num, by norm_num⟩
  · refine ⟨450, 300, by norm_num, by norm_num, by norm_num⟩
  · refine ⟨204, 204, by norm_num, by norm_num, by norm_num⟩
  · refine ⟨4212, 936, by norm_num, by norm_num, by norm_num⟩
  · refine ⟨1908, 636, by norm_num, by norm_num, by norm_num⟩
  · refine ⟨3456, 864, by norm_num, by norm_num, by norm_num⟩
  · refine ⟨55, 110, by norm_num, by norm_num, by norm_num⟩
  · refine ⟨224, 224, by norm_num, by norm_num, by norm_num⟩
  · refine ⟨1425, 570, by norm_num, by norm_num, by norm_num⟩
  · refine ⟨58, 116, by norm_num, by norm_num, by norm_num⟩
  · refine ⟨236, 236, by norm_num, by norm_num, by norm_num⟩
  · refine ⟨60, 120, by norm_num, by norm_num, by norm_num⟩
  · refine ⟨10309, 1586, by norm_num, by norm_num, by norm_num⟩
  · refine ⟨62, 124, by norm_num, by norm_num, by norm_num⟩
  · refine ⟨63, 126, by norm_num, by norm_num, by norm_num⟩
  · refine ⟨256, 256, by norm_num, by norm_num, by norm_num⟩
  · refine ⟨65, 130, by norm_num, by norm_num, by norm_num⟩
  · refine ⟨264, 264, by norm_num, by norm_num, by norm_num⟩
  · refine ⟨67, 134, by norm_num, by norm_num, by norm_num⟩
  · refine ⟨1088, 544, by norm_num, by norm_num, by norm_num⟩
  · refine ⟨1725, 690, by norm_num, by norm_num, by norm_num⟩
  · refine ⟨280, 280, by norm_num, by norm_num, by norm_num⟩
  · refine ⟨284, 284, by norm_num, by norm_num, by norm_num⟩
  · refine ⟨1152, 576, by norm_num, by norm_num, by norm_num⟩
  · refine ⟨73, 146, by norm_num, by norm_num, by norm_num⟩
  · refine ⟨666, 444, by norm_num, by norm_num, by norm_num⟩
  · refine ⟨75, 150, by norm_num, by norm_num, by norm_num⟩
  · refine ⟨1900, 760, by norm_num, by norm_num, by norm_num⟩
  · refine ⟨17325, 2310, by norm_num, by norm_num, by norm_num⟩
  · refine ⟨78, 156, by norm_num, by norm_num, by norm_num⟩
  · refine ⟨711, 474, by norm_num, by norm_num, by norm_num⟩
  · refine ⟨80, 160, by norm_num, by norm_num, by norm_num⟩
  · refine ⟨13689, 2106, by norm_num, by norm_num, by norm_num⟩
  · refine ⟨8200, 1640, by norm_num, by norm_num, by norm_num⟩
  · refine ⟨6723, 1494, by norm_num, by norm_num, by norm_num⟩
  · refine ⟨4116, 1176, by norm_num, by norm_num, by norm_num⟩
  · refine ⟨85, 170, by norm_num, by norm_num, by norm_num⟩
  · refine ⟨2150, 860, by norm_num, by norm_num, by norm_num⟩
  · refine ⟨1392, 696, by norm_num, by norm_num, by norm_num⟩
  · refine ⟨88, 176, by norm_num, by norm_num, by norm_num⟩
  · refine ⟨2225, 890, by norm_num, by norm_num, by norm_num⟩
  · refine ⟨90, 180, by norm_num, by norm_num, by norm_num⟩
  · refine ⟨2275, 910, by norm_num, by norm_num, by norm_num⟩
  · refine ⟨92, 184, by norm_num, by norm_num, by norm_num⟩
  · refine ⟨2325, 930, by norm_num, by norm_num, by norm_num⟩
  · refine ⟨4606, 1316, by norm_num, by norm_num, by norm_num⟩
  · refine ⟨855, 570, by norm_num, by norm_num, by norm_num⟩
  · refine ⟨384, 384, by norm_num, by norm_num, by norm_num⟩
  · refine ⟨9700, 1940, by norm_num, by norm_num, by norm_num⟩
  · refine ⟨1568, 784, by norm_num, by norm_num, by norm_num⟩
  · refine ⟨396, 396, by norm_num, by norm_num, by norm_num⟩
  · refine ⟨400, 400, by norm_num, by norm_num, by norm_num⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a212275.main := by
  intro h1 h2 n hn
  by_cases hN : n ≤ 100
  · exact finite n hn hN
  · have hc : 100 < n := by omega
    obtain ⟨t, htpos, htprime⟩ : ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * n ^ 2 * t ^ 2 + 1) := by
      by_cases hpar : n % 2 = 0
      · exact h1 n hc hpar
      · exact h2 n hc (by have := Nat.mod_lt n (by norm_num : 0 < 2); omega)
    refine ⟨n * t ^ 2, 2 * n * t, by positivity, ?_, ?_⟩
    · ring
    · have heq : 4 * n * (n * t ^ 2) + 1 = 4 * n ^ 2 * t ^ 2 + 1 := by ring
      rw [heq]
      exact htprime

end OMA.R_oeis_a212275_R1
