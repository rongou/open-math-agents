import OMAReductions.R_oeis_a002450_R1_H2_R1_H4_R1_H4_R1

/-!
Reduction oeis-a002450.R1.H2.R1.H4.R1.H4.R1.H4.R1 of step H4 of oeis-a002450.R1.H2.R1.H4.R1.H4.R1
(75 Collatz residue classes modulo 131072 = 2^17).

Lifts each class 8 bits to 19200 classes modulo 2^25 = 33554432, certifies 7836 classes
(40.81% eliminated) whose accelerated Collatz trajectory stays affine and drops strictly below its
starting value within at most 25 accelerated steps, and partitions the 11364 surviving classes
across H1..H4 via Nat.testBit.
-/

namespace OMA.R_oeis_a002450_R1_H2_R1_H4_R1_H4_R1_H4_R1

open OMA.S_oeis_a002450 Function

def H1 : Prop := ∀ n : ℕ, 1 < n → n % 2 = 1 →
  n % 131072 ∈ ([110843, 111079, 111087, 111103, 111343, 111359, 111583, 111615, 111847, 111855, 112095, 112127, 112359, 112383, 112607, 112639, 112879, 112891, 112895] : List ℕ) →
  (0xa088a00080880080a0088008a0808000a088a00080880080a0088008a080800075447d636d4465635524694774436d6075447d636d4465635524694774436d6e7ca7fe6ffebe7eee7ebffaee3effeebe7ca7fe6ffebe7eee7ebffaee3effeebf6fffffff7fffffff7df7ff7fffff7fff6fffffff7fffffff7df7ff7fffff7ff088008a0808000a088a00080880080a0088008a0808000a088a00080880080a0cfd7ff5dc7dffdd7cf94ffcdffd7cfddcfd7ff5dc7dffdd7cf94ffcdffd7cfdd80a0088008a0808000a088a00080880080a0088008a0808000a088a000808800022002282020002822280020220020280220022820200028222800202200202886dac0ea88fac6da88cac6aa48d28ee886dac0ea88fac6da88cac6aa48d28ee8ffbfffffbfffb7ffffffbfffffffbefbffbfffffbfffb7ffffffbfffffffbefbffeebe7ca7fe6ffebe7eee7ebffaee3effeebe7ca7fe6ffebe7eee7ebffaee3e53ff37ff5f3f773f5ffd771f7ff75f3e53ff37ff5f3f773f5ffd771f7ff75f3e5635524694774436d6075447d636d4465635524694774436d6075447d636d446d7cf94ffcdffd7cfddcfd7ff5dc7dffdd7cf94ffcdffd7cfddcfd7ff5dc7dffdff7fffff7fff6fffffff7fffffff7df7ff7fffff7fff6fffffff7fffffff7df72822280020220020280220022820200028222800202200202802200228202000e886dac0ea88fac6da88cac6aa48d28ee886dac0ea88fac6da88cac6aa48d28eba21b6b03aa23eb1b6a232b1aa9234a3ba21b6b03aa23eb1b6a232b1aa9234a3effefffffefffedffffffefffffffefbeffefffffefffedffffffefffffffefb : ℕ).testBit (([110843, 111079, 111087, 111103, 111343, 111359, 111583, 111615, 111847, 111855, 112095, 112127, 112359, 112383, 112607, 112639, 112879, 112891, 112895] : List ℕ).idxOf (n % 131072) * 256 + n / 131072 % 256) = true →
  ∃ k : ℕ, collatz^[k] n < n

def H2 : Prop := ∀ n : ℕ, 1 < n → n % 2 = 1 →
  n % 131072 ∈ ([113119, 113135, 113151, 113383, 113391, 113403, 113407, 113659, 113663, 113903, 113919, 114159, 114175, 114431, 114683, 114687, 126975, 127215, 127227] : List ℕ) →
  (0xfaee3effeebe7ca7fe6ffebe7eee7ebffaee3effeebe7ca7fe6ffebe7eee7ebffffffdf7dffdfffffdfffdbffffffdfffffffdf7dffdfffffdfffdbffffffdfffefffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff022002282020002822280020220020280220022820200028222800202200202836d4465635524694774436d6075447d636d4465635524694774436d6075447d6ff7fff6fffffff7fffffff7df7ff7fffff7fff6fffffff7fffffff7df7ff7fff11140010110010140110011410100014111400101100101401100114101000147cfddcfd7ff5dc7dffdd7cf94ffcdffd7cfddcfd7ff5dc7dffdd7cf94ffcdffda232b1aa9234a3ba21b6b03aa23eb1b6a232b1aa9234a3ba21b6b03aa23eb1b610db581d511f58db511958d5491a51dd10db581d511f58db511958d5491a51dd7d636d4465635524694774436d6075447d636d4465635524694774436d60754480880080a0088008a0808000a088a00080880080a0088008a0808000a088a000f5dc7dffdd7cf94ffcdffd7cfddcfd7ff5dc7dffdd7cf94ffcdffd7cfddcfd7faa23eb1b6a232b1aa9234a3ba21b6b03aa23eb1b6a232b1aa9234a3ba21b6b03dffdd7cf94ffcdffd7cfddcfd7ff5dc7dffdd7cf94ffcdffd7cfddcfd7ff5dc77fffffff7df7ff7fffff7fff6fffffff7fffffff7df7ff7fffff7fff6fffffffdac0ea88fac6da88cac6aa48d28ee886dac0ea88fac6da88cac6aa48d28ee8864044004050044004504040005044500040440040500440045040400050445000 : ℕ).testBit (([113119, 113135, 113151, 113383, 113391, 113403, 113407, 113659, 113663, 113903, 113919, 114159, 114175, 114431, 114683, 114687, 126975, 127215, 127227] : List ℕ).idxOf (n % 131072) * 256 + n / 131072 % 256) = true →
  ∃ k : ℕ, collatz^[k] n < n

def H3 : Prop := ∀ n : ℕ, 1 < n → n % 2 = 1 →
  n % 131072 ∈ ([127231, 127455, 127463, 127471, 127487, 127719, 127727, 127743, 127967, 127999, 128231, 128239, 128511, 128743, 128767, 129023, 129263, 129275, 129279] : List ℕ) →
  (0x65635524694774436d6075447d636d4465635524694774436d6075447d636d440504450004044004050044004504040005044500040440040500440045040400f5ffd771f7ff75f3e53ff37ff5f3f773f5ffd771f7ff75f3e53ff37ff5f3f773ffaee3effeebe7ca7fe6ffebe7eee7ebffaee3effeebe7ca7fe6ffebe7eee7eb1f7ff75f3e53ff37ff5f3f773f5ffd771f7ff75f3e53ff37ff5f3f773f5ffd774ffcdffd7cfddcfd7ff5dc7dffdd7cf94ffcdffd7cfddcfd7ff5dc7dffdd7cf981d511f58db511958d5491a51dd10db581d511f58db511958d5491a51dd10db5ffffff7df7ff7fffff7fff6fffffff7fffffff7df7ff7fffff7fff6fffffff7f24694774436d6075447d636d4465635524694774436d6075447d636d446563557cfddcfd7ff5dc7dffdd7cf94ffcdffd7cfddcfd7ff5dc7dffdd7cf94ffcdffd6ffebe7eee7ebffaee3effeebe7ca7fe6ffebe7eee7ebffaee3effeebe7ca7fe37ff5f3f773f5ffd771f7ff75f3e53ff37ff5f3f773f5ffd771f7ff75f3e53ff771f7ff75f3e53ff37ff5f3f773f5ffd771f7ff75f3e53ff37ff5f3f773f5ffdd4465635524694774436d6075447d636d4465635524694774436d6075447d636a9234a3ba21b6b03aa23eb1b6a232b1aa9234a3ba21b6b03aa23eb1b6a232b1af7df7ff7fffff7fff6fffffff7fffffff7df7ff7fffff7fff6fffffff7fffffff5ffd771f7ff75f3e53ff37ff5f3f773f5ffd771f7ff75f3e53ff37ff5f3f773a9234a3ba21b6b03aa23eb1b6a232b1aa9234a3ba21b6b03aa23eb1b6a232b1a08000a088a00080880080a0088008a0808000a088a00080880080a0088008a08 : ℕ).testBit (([127231, 127455, 127463, 127471, 127487, 127719, 127727, 127743, 127967, 127999, 128231, 128239, 128511, 128743, 128767, 129023, 129263, 129275, 129279] : List ℕ).idxOf (n % 131072) * 256 + n / 131072 % 256) = true →
  ∃ k : ℕ, collatz^[k] n < n

def H4 : Prop := ∀ n : ℕ, 1 < n → n % 2 = 1 →
  n % 131072 ∈ ([129503, 129519, 129535, 129767, 129775, 129791, 130031, 130047, 130287, 130299, 130303, 130527, 130559, 130799, 130815, 131055, 131067, 131071] : List ℕ) →
  (0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff81d511f58db511958d5491a51dd10db581d511f58db511958d5491a51dd10db5ee886dac0ea88fac6da88cac6aa48d28ee886dac0ea88fac6da88cac6aa48d28f7fffffff7df7ff7fffff7fff6fffffff7fffffff7df7ff7fffff7fff6ffffff2200228202000282228002022002028022002282020002822280020220020280ee7ebffaee3effeebe7ca7fe6ffebe7eee7ebffaee3effeebe7ca7fe6ffebe7e4040005044500040440040500440045040400050445000404400405004400450ffd771f7ff75f3e53ff37ff5f3f773f5ffd771f7ff75f3e53ff37ff5f3f773f500440045040400050445000404400405004400450404000504450004044004053ff37ff5f3f773f5ffd771f7ff75f3e53ff37ff5f3f773f5ffd771f7ff75f3e5ffdfffdbffffffdfffffffdf7dffdfffffdfffdbffffffdfffffffdf7dffdfffac6da88cac6aa48d28ee886dac0ea88fac6da88cac6aa48d28ee886dac0ea88f886dac0ea88fac6da88cac6aa48d28ee886dac0ea88fac6da88cac6aa48d28ee822280020220020280220022820200028222800202200202802200228202000253ff37ff5f3f773f5ffd771f7ff75f3e53ff37ff5f3f773f5ffd771f7ff75f3eeebe7ca7fe6ffebe7eee7ebffaee3effeebe7ca7fe6ffebe7eee7ebffaee3eff7ff7fffff7fff6fffffff7fffffff7df7ff7fffff7fff6fffffff7fffffff7df4a3ba21b6b03aa23eb1b6a232b1aa9234a3ba21b6b03aa23eb1b6a232b1aa923 : ℕ).testBit (([129503, 129519, 129535, 129767, 129775, 129791, 130031, 130047, 130287, 130299, 130303, 130527, 130559, 130799, 130815, 131055, 131067, 131071] : List ℕ).idxOf (n % 131072) * 256 + n / 131072 % 256) = true →
  ∃ k : ℕ, collatz^[k] n < n

section Helpers

private def M1 : ℕ := 0xa088a00080880080a0088008a0808000a088a00080880080a0088008a080800075447d636d4465635524694774436d6075447d636d4465635524694774436d6e7ca7fe6ffebe7eee7ebffaee3effeebe7ca7fe6ffebe7eee7ebffaee3effeebf6fffffff7fffffff7df7ff7fffff7fff6fffffff7fffffff7df7ff7fffff7ff088008a0808000a088a00080880080a0088008a0808000a088a00080880080a0cfd7ff5dc7dffdd7cf94ffcdffd7cfddcfd7ff5dc7dffdd7cf94ffcdffd7cfdd80a0088008a0808000a088a00080880080a0088008a0808000a088a000808800022002282020002822280020220020280220022820200028222800202200202886dac0ea88fac6da88cac6aa48d28ee886dac0ea88fac6da88cac6aa48d28ee8ffbfffffbfffb7ffffffbfffffffbefbffbfffffbfffb7ffffffbfffffffbefbffeebe7ca7fe6ffebe7eee7ebffaee3effeebe7ca7fe6ffebe7eee7ebffaee3e53ff37ff5f3f773f5ffd771f7ff75f3e53ff37ff5f3f773f5ffd771f7ff75f3e5635524694774436d6075447d636d4465635524694774436d6075447d636d446d7cf94ffcdffd7cfddcfd7ff5dc7dffdd7cf94ffcdffd7cfddcfd7ff5dc7dffdff7fffff7fff6fffffff7fffffff7df7ff7fffff7fff6fffffff7fffffff7df72822280020220020280220022820200028222800202200202802200228202000e886dac0ea88fac6da88cac6aa48d28ee886dac0ea88fac6da88cac6aa48d28eba21b6b03aa23eb1b6a232b1aa9234a3ba21b6b03aa23eb1b6a232b1aa9234a3effefffffefffedffffffefffffffefbeffefffffefffedffffffefffffffefb
private def M2 : ℕ := 0xfaee3effeebe7ca7fe6ffebe7eee7ebffaee3effeebe7ca7fe6ffebe7eee7ebffffffdf7dffdfffffdfffdbffffffdfffffffdf7dffdfffffdfffdbffffffdfffefffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff022002282020002822280020220020280220022820200028222800202200202836d4465635524694774436d6075447d636d4465635524694774436d6075447d6ff7fff6fffffff7fffffff7df7ff7fffff7fff6fffffff7fffffff7df7ff7fff11140010110010140110011410100014111400101100101401100114101000147cfddcfd7ff5dc7dffdd7cf94ffcdffd7cfddcfd7ff5dc7dffdd7cf94ffcdffda232b1aa9234a3ba21b6b03aa23eb1b6a232b1aa9234a3ba21b6b03aa23eb1b610db581d511f58db511958d5491a51dd10db581d511f58db511958d5491a51dd7d636d4465635524694774436d6075447d636d4465635524694774436d60754480880080a0088008a0808000a088a00080880080a0088008a0808000a088a000f5dc7dffdd7cf94ffcdffd7cfddcfd7ff5dc7dffdd7cf94ffcdffd7cfddcfd7faa23eb1b6a232b1aa9234a3ba21b6b03aa23eb1b6a232b1aa9234a3ba21b6b03dffdd7cf94ffcdffd7cfddcfd7ff5dc7dffdd7cf94ffcdffd7cfddcfd7ff5dc77fffffff7df7ff7fffff7fff6fffffff7fffffff7df7ff7fffff7fff6fffffffdac0ea88fac6da88cac6aa48d28ee886dac0ea88fac6da88cac6aa48d28ee8864044004050044004504040005044500040440040500440045040400050445000
private def M3 : ℕ := 0x65635524694774436d6075447d636d4465635524694774436d6075447d636d440504450004044004050044004504040005044500040440040500440045040400f5ffd771f7ff75f3e53ff37ff5f3f773f5ffd771f7ff75f3e53ff37ff5f3f773ffaee3effeebe7ca7fe6ffebe7eee7ebffaee3effeebe7ca7fe6ffebe7eee7eb1f7ff75f3e53ff37ff5f3f773f5ffd771f7ff75f3e53ff37ff5f3f773f5ffd774ffcdffd7cfddcfd7ff5dc7dffdd7cf94ffcdffd7cfddcfd7ff5dc7dffdd7cf981d511f58db511958d5491a51dd10db581d511f58db511958d5491a51dd10db5ffffff7df7ff7fffff7fff6fffffff7fffffff7df7ff7fffff7fff6fffffff7f24694774436d6075447d636d4465635524694774436d6075447d636d446563557cfddcfd7ff5dc7dffdd7cf94ffcdffd7cfddcfd7ff5dc7dffdd7cf94ffcdffd6ffebe7eee7ebffaee3effeebe7ca7fe6ffebe7eee7ebffaee3effeebe7ca7fe37ff5f3f773f5ffd771f7ff75f3e53ff37ff5f3f773f5ffd771f7ff75f3e53ff771f7ff75f3e53ff37ff5f3f773f5ffd771f7ff75f3e53ff37ff5f3f773f5ffdd4465635524694774436d6075447d636d4465635524694774436d6075447d636a9234a3ba21b6b03aa23eb1b6a232b1aa9234a3ba21b6b03aa23eb1b6a232b1af7df7ff7fffff7fff6fffffff7fffffff7df7ff7fffff7fff6fffffff7fffffff5ffd771f7ff75f3e53ff37ff5f3f773f5ffd771f7ff75f3e53ff37ff5f3f773a9234a3ba21b6b03aa23eb1b6a232b1aa9234a3ba21b6b03aa23eb1b6a232b1a08000a088a00080880080a0088008a0808000a088a00080880080a0088008a08
private def M4 : ℕ := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff81d511f58db511958d5491a51dd10db581d511f58db511958d5491a51dd10db5ee886dac0ea88fac6da88cac6aa48d28ee886dac0ea88fac6da88cac6aa48d28f7fffffff7df7ff7fffff7fff6fffffff7fffffff7df7ff7fffff7fff6ffffff2200228202000282228002022002028022002282020002822280020220020280ee7ebffaee3effeebe7ca7fe6ffebe7eee7ebffaee3effeebe7ca7fe6ffebe7e4040005044500040440040500440045040400050445000404400405004400450ffd771f7ff75f3e53ff37ff5f3f773f5ffd771f7ff75f3e53ff37ff5f3f773f500440045040400050445000404400405004400450404000504450004044004053ff37ff5f3f773f5ffd771f7ff75f3e53ff37ff5f3f773f5ffd771f7ff75f3e5ffdfffdbffffffdfffffffdf7dffdfffffdfffdbffffffdfffffffdf7dffdfffac6da88cac6aa48d28ee886dac0ea88fac6da88cac6aa48d28ee886dac0ea88f886dac0ea88fac6da88cac6aa48d28ee886dac0ea88fac6da88cac6aa48d28ee822280020220020280220022820200028222800202200202802200228202000253ff37ff5f3f773f5ffd771f7ff75f3e53ff37ff5f3f773f5ffd771f7ff75f3eeebe7ca7fe6ffebe7eee7ebffaee3effeebe7ca7fe6ffebe7eee7ebffaee3eff7ff7fffff7fff6fffffff7fffffff7df7ff7fffff7fff6fffffff7fffffff7df4a3ba21b6b03aa23eb1b6a232b1aa9234a3ba21b6b03aa23eb1b6a232b1aa923

private def G1 : List ℕ := [110843, 111079, 111087, 111103, 111343, 111359, 111583, 111615, 111847, 111855, 112095, 112127, 112359, 112383, 112607, 112639, 112879, 112891, 112895]
private def G2 : List ℕ := [113119, 113135, 113151, 113383, 113391, 113403, 113407, 113659, 113663, 113903, 113919, 114159, 114175, 114431, 114683, 114687, 126975, 127215, 127227]
private def G3 : List ℕ := [127231, 127455, 127463, 127471, 127487, 127719, 127727, 127743, 127967, 127999, 128231, 128239, 128511, 128743, 128767, 129023, 129263, 129275, 129279]
private def G4 : List ℕ := [129503, 129519, 129535, 129767, 129775, 129791, 130031, 130047, 130287, 130299, 130303, 130527, 130559, 130799, 130815, 131055, 131067, 131071]

private lemma list_part : ([110843, 111079, 111087, 111103, 111343, 111359, 111583, 111615, 111847, 111855, 112095, 112127, 112359, 112383, 112607, 112639, 112879, 112891, 112895, 113119, 113135, 113151, 113383, 113391, 113403, 113407, 113659, 113663, 113903, 113919, 114159, 114175, 114431, 114683, 114687, 126975, 127215, 127227, 127231, 127455, 127463, 127471, 127487, 127719, 127727, 127743, 127967, 127999, 128231, 128239, 128511, 128743, 128767, 129023, 129263, 129275, 129279, 129503, 129519, 129535, 129767, 129775, 129791, 130031, 130047, 130287, 130299, 130303, 130527, 130559, 130799, 130815, 131055, 131067, 131071] : List ℕ) = G1 ++ G2 ++ G3 ++ G4 := rfl

private def accelStep (v : ℕ) : ℕ :=
  if v % 2 = 0 then v / 2 else (3 * v + 1) / 2

private def dropsAux (b0 : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | rem + 1, j, v, w =>
    if j ≤ 25 ∧ v < b0 ∧ w ≤ 33554432 + v then true
    else dropsAux b0 rem (j + 1) (accelStep v) (accelStep w)

private def checkClass (mask b0 idx : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | count + 1, t =>
    (mask.testBit (idx * 256 + t) ||
      dropsAux (b0 + 131072 * t) 25 1 (accelStep (b0 + 131072 * t))
        (accelStep (33554432 + (b0 + 131072 * t)))) &&
    checkClass mask b0 idx count (t + 1)

private def checkGroups (mask : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | idx, b0 :: bs => checkClass mask b0 idx 256 0 && checkGroups mask (idx + 1) bs

private lemma dropsAux_sound (b0 : ℕ) : ∀ rem j v w : ℕ,
    v = accelStep^[j] b0 →
    w = accelStep^[j] (33554432 + b0) →
    dropsAux b0 rem j v w = true →
    ∃ j' : ℕ, j' ≤ 25 ∧ accelStep^[j'] b0 < b0 ∧
      accelStep^[j'] (33554432 + b0) ≤ 33554432 + accelStep^[j'] b0
  | 0, _, _, _, _, _, h => by cases h
  | rem + 1, j, v, w, hv, hw, h => by
    change (if j ≤ 25 ∧ v < b0 ∧ w ≤ 33554432 + v then true
      else dropsAux b0 rem (j + 1) (accelStep v) (accelStep w)) = true at h
    split_ifs at h with hcond
    · exact ⟨j, hcond.1, hv ▸ hcond.2.1, hv ▸ hw ▸ hcond.2.2⟩
    · have hv' : accelStep v = accelStep^[j + 1] b0 := by
        rw [hv, iterate_succ_apply']
      have hw' : accelStep w = accelStep^[j + 1] (33554432 + b0) := by
        rw [hw, iterate_succ_apply']
      exact dropsAux_sound b0 rem (j + 1) (accelStep v) (accelStep w) hv' hw' h

private lemma checkClass_sound (mask b0 idx : ℕ) : ∀ count t : ℕ,
    checkClass mask b0 idx count t = true →
    ∀ t' : ℕ, t ≤ t' → t' < t + count →
      mask.testBit (idx * 256 + t') = true ∨
        dropsAux (b0 + 131072 * t') 25 1 (accelStep (b0 + 131072 * t'))
          (accelStep (33554432 + (b0 + 131072 * t'))) = true
  | 0, _, _, _, ht1, ht2 => by omega
  | count + 1, t, hchk, t', ht1, ht2 => by
    change ((mask.testBit (idx * 256 + t) ||
      dropsAux (b0 + 131072 * t) 25 1 (accelStep (b0 + 131072 * t))
        (accelStep (33554432 + (b0 + 131072 * t)))) &&
      checkClass mask b0 idx count (t + 1)) = true at hchk
    rcases Bool.and_eq_true_iff.mp hchk with ⟨hhead, htail⟩
    rcases eq_or_lt_of_le ht1 with rfl | hgt
    · exact Bool.or_eq_true_iff.mp hhead
    · exact checkClass_sound mask b0 idx count (t + 1) htail t' (by omega) (by omega)

private lemma checkGroups_sound (mask : ℕ) : ∀ (idx : ℕ) (gs : List ℕ),
    checkGroups mask idx gs = true →
    ∀ x ∈ gs, ∀ t < 256,
      mask.testBit ((idx + gs.idxOf x) * 256 + t) = true ∨
        dropsAux (x + 131072 * t) 25 1 (accelStep (x + 131072 * t))
          (accelStep (33554432 + (x + 131072 * t))) = true
  | _, [], _, _, hx, _, _ => by cases hx
  | idx, b0 :: bs, hchk, x, hx, t, ht => by
    change (checkClass mask b0 idx 256 0 && checkGroups mask (idx + 1) bs) = true at hchk
    rcases Bool.and_eq_true_iff.mp hchk with ⟨hhead, htail⟩
    by_cases heq : b0 = x
    · subst heq
      rw [List.idxOf_cons_self, Nat.add_zero]
      exact checkClass_sound mask b0 idx 256 0 hhead t (Nat.zero_le _) ht
    · have hx' : x ∈ bs := (List.mem_cons.mp hx).resolve_left (Ne.symm heq)
      rw [List.idxOf_cons_ne _ heq, show idx + (bs.idxOf x + 1) = (idx + 1) + bs.idxOf x by omega]
      exact checkGroups_sound mask (idx + 1) bs htail x hx' t ht

private lemma groups_ok :
    checkGroups M1 0 G1 = true ∧ checkGroups M2 0 G2 = true ∧
    checkGroups M3 0 G3 = true ∧ checkGroups M4 0 G4 = true := by
  decide +kernel

private lemma solve_group {n mask : ℕ} {gs : List ℕ}
    (hn : 1 < n) (hodd : n % 2 = 1)
    (hmem : n % 131072 ∈ gs)
    (hchk : checkGroups mask 0 gs = true)
    (hh : ∀ n' : ℕ, 1 < n' → n' % 2 = 1 → n' % 131072 ∈ gs →
      mask.testBit (gs.idxOf (n' % 131072) * 256 + n' / 131072 % 256) = true →
      ∃ k : ℕ, collatz^[k] n' < n') :
    ∃ k : ℕ, collatz^[k] n < n := by
  have ht : n / 131072 % 256 < 256 := Nat.mod_lt _ (by norm_num)
  have hres := checkGroups_sound mask 0 gs hchk (n % 131072) hmem (n / 131072 % 256) ht
  rw [Nat.zero_add] at hres
  rcases hres with hbit | hdrop
  · exact hh n hn hodd hmem hbit
  · let b := n % 131072 + 131072 * (n / 131072 % 256)
    let q := n / 33554432
    have hb_eq : b = n % 33554432 := by
      have h1 : n % 33554432 % 131072 = n % 131072 := Nat.mod_mod_of_dvd n (by norm_num)
      have h2 : n % 33554432 / 131072 = n / 131072 % 256 := by
        rw [show (33554432 : ℕ) = 131072 * 256 by norm_num]
        exact Nat.mod_mul_right_div_self n 131072 256
      dsimp [b]
      rw [← h1, ← h2, add_comm]
      exact Nat.div_add_mod (n % 33554432) 131072
    have hnq : n = 33554432 * q + b := by
      dsimp [q]
      rw [hb_eq]
      exact (Nat.div_add_mod n 33554432).symm
    obtain ⟨j, hj, hlt, hslope⟩ := dropsAux_sound b 25 1 (accelStep b) (accelStep (33554432 + b))
      rfl rfl hdrop
    let d := 2 ^ (25 - j)
    have hd : 2 ^ j * d = 33554432 := by
      dsimp [d]
      rw [← pow_add, show j + (25 - j) = 25 by omega]
      norm_num
    obtain ⟨a, ha⟩ := OMA.R_oeis_a002450_R1_H2_R1.residue_affine accelStep (fun _ => rfl) j b
    have ha' := ha d
    rw [hd] at ha'
    have had : a * d ≤ 33554432 := by omega
    have hcalc : accelStep^[j] n = a * d * q + accelStep^[j] b := by
      calc accelStep^[j] n = accelStep^[j] (2 ^ j * (d * q) + b) := by
            rw [← Nat.mul_assoc, hd, ← hnq]
        _ = a * d * q + accelStep^[j] b := by rw [ha, Nat.mul_assoc]
    obtain ⟨k, hk⟩ := OMA.R_oeis_a002450_R1_H2_R1.accelerated_iterate accelStep (fun _ => rfl) n j
    exact ⟨k, by rw [hk, hcalc]; have := Nat.mul_le_mul_right q had; omega⟩

end Helpers

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a002450_R1_H2_R1_H4_R1_H4_R1.H4 := by
  intro h1 h2 h3 h4 n hn hodd hmem
  rw [list_part] at hmem
  simp only [List.mem_append] at hmem
  rcases hmem with ((m1 | m2) | m3) | m4
  · exact solve_group hn hodd m1 groups_ok.1 h1
  · exact solve_group hn hodd m2 groups_ok.2.1 h2
  · exact solve_group hn hodd m3 groups_ok.2.2.1 h3
  · exact solve_group hn hodd m4 groups_ok.2.2.2 h4

end OMA.R_oeis_a002450_R1_H2_R1_H4_R1_H4_R1_H4_R1
