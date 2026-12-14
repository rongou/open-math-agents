import OMAReductions.R_oeis_a002450_R1_H2_R1_H4_R1_H3_R1

/-!
Reduction oeis-a002450.R1.H2.R1.H4.R1.H3.R1.H3.R1 of step H3 of oeis-a002450.R1.H2.R1.H4.R1.H3.R1
(76 Collatz residue classes modulo 131072 = 2^17).

Lifts each class 8 bits to 19456 classes modulo 2^25 = 33554432, certifies 8566 classes
(44.03% eliminated) whose accelerated Collatz trajectory stays affine and drops strictly below its
starting value within at most 25 accelerated steps, and partitions the 10890 surviving classes
across H1..H4 via Nat.testBit.
-/

namespace OMA.R_oeis_a002450_R1_H2_R1_H4_R1_H3_R1_H3_R1

open OMA.S_oeis_a002450 Function

def H1 : Prop := ∀ n : ℕ, 1 < n → n % 2 = 1 →
  n % 131072 ∈ ([73979, 74215, 74223, 74239, 74471, 74479, 74491, 74495, 74719, 74751, 74983, 74991, 75003, 75007, 75231, 75239, 75263, 75503, 75519] : List ℕ) →
  (0xb1b6a232b1aa9234a3ba21b6b03aa23eb1b6a232b1aa9234a3ba21b6b03aa23e491a51dd10db581d511f58db511958d5491a51dd10db581d511f58db511958d5a88fac6da88cac6aa48d28ee886dac0ea88fac6da88cac6aa48d28ee886dac0eda88cac6aa48d28ee886dac0ea88fac6da88cac6aa48d28ee886dac0ea88fac6a88fac6da88cac6aa48d28ee886dac0ea88fac6da88cac6aa48d28ee886dac0ed10db581d511f58db511958d5491a51dd10db581d511f58db511958d5491a51daa9234a3ba21b6b03aa23eb1b6a232b1aa9234a3ba21b6b03aa23eb1b6a232b1d7cf94ffcdffd7cfddcfd7ff5dc7dffdd7cf94ffcdffd7cfddcfd7ff5dc7dffd2800202200202802200228202000282228002022002028022002282020002822e886dac0ea88fac6da88cac6aa48d28ee886dac0ea88fac6da88cac6aa48d28ee886dac0ea88fac6da88cac6aa48d28ee886dac0ea88fac6da88cac6aa48d28e34a3ba21b6b03aa23eb1b6a232b1aa9234a3ba21b6b03aa23eb1b6a232b1aa9211f58db511958d5491a51dd10db581d511f58db511958d5491a51dd10db581d5f7ff7fffff7fff6fffffff7fffffff7df7ff7fffff7fff6fffffff7fffffff7d73f5ffd771f7ff75f3e53ff37ff5f3f773f5ffd771f7ff75f3e53ff37ff5f3f73e53ff37ff5f3f773f5ffd771f7ff75f3e53ff37ff5f3f773f5ffd771f7ff75f228202000282228002022002028022002282020002822280020220020280220008a0808000a088a00080880080a0088008a0808000a088a00080880080a00880fbeffefffffefffedffffffefffffffefbeffefffffefffedffffffefffffffe : ℕ).testBit (([73979, 74215, 74223, 74239, 74471, 74479, 74491, 74495, 74719, 74751, 74983, 74991, 75003, 75007, 75231, 75239, 75263, 75503, 75519] : List ℕ).idxOf (n % 131072) * 256 + n / 131072 % 256) = true →
  ∃ k : ℕ, collatz^[k] n < n

def H2 : Prop := ∀ n : ℕ, 1 < n → n % 2 = 1 →
  n % 131072 ∈ ([75771, 75775, 76007, 76015, 76027, 76031, 76255, 76287, 76519, 76527, 76539, 76543, 76799, 77031, 77039, 77051, 77055, 77295, 77311] : List ℕ) →
  (0x771f7ff75f3e53ff37ff5f3f773f5ffd771f7ff75f3e53ff37ff5f3f773f5ffd0202802200228202000282228002022002028022002282020002822280020220aa23eb1b6a232b1aa9234a3ba21b6b03aa23eb1b6a232b1aa9234a3ba21b6b03fefffffffefbeffefffffefffedffffffefffffffefbeffefffffefffedffffffffdf7dffdfffffdfffdbffffffdfffffffdf7dffdfffffdfffdbffffffdffffe53ff37ff5f3f773f5ffd771f7ff75f3e53ff37ff5f3f773f5ffd771f7ff75f3ff9bffaf9fbb9faffebb8fbffbaf9f29ff9bffaf9fbb9faffebb8fbffbaf9f291a51dd10db581d511f58db511958d5491a51dd10db581d511f58db511958d54901011001014011001141010001411140010110010140110011410100014111400a088a00080880080a0088008a0808000a088a00080880080a0088008a080800aa9234a3ba21b6b03aa23eb1b6a232b1aa9234a3ba21b6b03aa23eb1b6a232b1ffbaf9f29ff9bffaf9fbb9faffebb8fbffbaf9f29ff9bffaf9fbb9faffebb8fbdd10db581d511f58db511958d5491a51dd10db581d511f58db511958d5491a5111958d5491a51dd10db581d511f58db511958d5491a51dd10db581d511f58db50014111400101100101401100114101000141114001011001014011001141010cfd7ff5dc7dffdd7cf94ffcdffd7cfddcfd7ff5dc7dffdd7cf94ffcdffd7cfdd0228202000282228002022002028022002282020002822280020220020280220affebb8fbffbaf9f29ff9bffaf9fbb9faffebb8fbffbaf9f29ff9bffaf9fbb9fac0ea88fac6da88cac6aa48d28ee886dac0ea88fac6da88cac6aa48d28ee886d : ℕ).testBit (([75771, 75775, 76007, 76015, 76027, 76031, 76255, 76287, 76519, 76527, 76539, 76543, 76799, 77031, 77039, 77051, 77055, 77295, 77311] : List ℕ).idxOf (n % 131072) * 256 + n / 131072 % 256) = true →
  ∃ k : ℕ, collatz^[k] n < n

def H3 : Prop := ∀ n : ℕ, 1 < n → n % 2 = 1 →
  n % 131072 ∈ ([77551, 77567, 90363, 90591, 90599, 90607, 90623, 90855, 90863, 90875, 90879, 91103, 91375, 91391, 91615, 91631, 91647, 92159, 92391] : List ℕ) →
  (0x11f58db511958d5491a51dd10db581d511f58db511958d5491a51dd10db581d5ffffffffffffffffffffffefffffffffffffffffffffffffffffffefffffffffa232b1aa9234a3ba21b6b03aa23eb1b6a232b1aa9234a3ba21b6b03aa23eb1b60220020280220022820200028222800202200202802200228202000282228002ffff7fff6fffffff7fffffff7df7ff7fffff7fff6fffffff7fffffff7df7ff7faffebb8fbffbaf9f29ff9bffaf9fbb9faffebb8fbffbaf9f29ff9bffaf9fbb9f37ff5f3f773f5ffd771f7ff75f3e53ff37ff5f3f773f5ffd771f7ff75f3e53ffa0808000a088a00080880080a0088008a0808000a088a00080880080a0088008dac0ea88fac6da88cac6aa48d28ee886dac0ea88fac6da88cac6aa48d28ee886fbaf9f29ff9bffaf9fbb9faffebb8fbffbaf9f29ff9bffaf9fbb9faffebb8fbfcac6aa48d28ee886dac0ea88fac6da88cac6aa48d28ee886dac0ea88fac6da88f29ff9bffaf9fbb9faffebb8fbffbaf9f29ff9bffaf9fbb9faffebb8fbffbaf9ff7fffffff7df7ff7fffff7fff6fffffff7fffffff7df7ff7fffff7fff6fffff1f58db511958d5491a51dd10db581d511f58db511958d5491a51dd10db581d516da88cac6aa48d28ee886dac0ea88fac6da88cac6aa48d28ee886dac0ea88fac0a0088008a0808000a088a00080880080a0088008a0808000a088a000808800811958d5491a51dd10db581d511f58db511958d5491a51dd10db581d511f58db5ebffaee3effeebe7ca7fe6ffebe7eee7ebffaee3effeebe7ca7fe6ffebe7eee77fffffff7df7ff7fffff7fff6fffffff7fffffff7df7ff7fffff7fff6fffffff : ℕ).testBit (([77551, 77567, 90363, 90591, 90599, 90607, 90623, 90855, 90863, 90875, 90879, 91103, 91375, 91391, 91615, 91631, 91647, 92159, 92391] : List ℕ).idxOf (n % 131072) * 256 + n / 131072 % 256) = true →
  ∃ k : ℕ, collatz^[k] n < n

def H4 : Prop := ∀ n : ℕ, 1 < n → n % 2 = 1 →
  n % 131072 ∈ ([92399, 92411, 92415, 92639, 92671, 92903, 92911, 92923, 92927, 93167, 93183, 93423, 93435, 93679, 93695, 93927, 93935, 93951, 106747] : List ℕ) →
  (0x4694774436d6075447d636d4465635524694774436d6075447d636d446563552ffffffdf7dffdfffffdfffdbffffffdfffffffdf7dffdfffffdfffdbffffffdf88fac6da88cac6aa48d28ee886dac0ea88fac6da88cac6aa48d28ee886dac0ea0014111400101100101401100114101000141114001011001014011001141010b1aa9234a3ba21b6b03aa23eb1b6a232b1aa9234a3ba21b6b03aa23eb1b6a23210db581d511f58db511958d5491a51dd10db581d511f58db511958d5491a51ddd511f58db511958d5491a51dd10db581d511f58db511958d5491a51dd10db581f29ff9bffaf9fbb9faffebb8fbffbaf9f29ff9bffaf9fbb9faffebb8fbffbaf97fff6fffffff7fffffff7df7ff7fffff7fff6fffffff7fffffff7df7ff7fffff5491a51dd10db581d511f58db511958d5491a51dd10db581d511f58db511958dfbb9faffebb8fbffbaf9f29ff9bffaf9fbb9faffebb8fbffbaf9f29ff9bffaf9ffbaf9f29ff9bffaf9fbb9faffebb8fbffbaf9f29ff9bffaf9fbb9faffebb8fb65635524694774436d6075447d636d4465635524694774436d6075447d636d44e886dac0ea88fac6da88cac6aa48d28ee886dac0ea88fac6da88cac6aa48d28efffffffffffffefffffffffffffffffffffffffffffffeffffffffffffffffffffffdfffdbffffffdfffffffdf7dffdfffffdfffdbffffffdfffffffdf7dffdf100101401100114101000141114001011001014011001141010001411140010188cac6aa48d28ee886dac0ea88fac6da88cac6aa48d28ee886dac0ea88fac6da1f7ff75f3e53ff37ff5f3f773f5ffd771f7ff75f3e53ff37ff5f3f773f5ffd77 : ℕ).testBit (([92399, 92411, 92415, 92639, 92671, 92903, 92911, 92923, 92927, 93167, 93183, 93423, 93435, 93679, 93695, 93927, 93935, 93951, 106747] : List ℕ).idxOf (n % 131072) * 256 + n / 131072 % 256) = true →
  ∃ k : ℕ, collatz^[k] n < n

section Helpers

private def M1 : ℕ := 0xb1b6a232b1aa9234a3ba21b6b03aa23eb1b6a232b1aa9234a3ba21b6b03aa23e491a51dd10db581d511f58db511958d5491a51dd10db581d511f58db511958d5a88fac6da88cac6aa48d28ee886dac0ea88fac6da88cac6aa48d28ee886dac0eda88cac6aa48d28ee886dac0ea88fac6da88cac6aa48d28ee886dac0ea88fac6a88fac6da88cac6aa48d28ee886dac0ea88fac6da88cac6aa48d28ee886dac0ed10db581d511f58db511958d5491a51dd10db581d511f58db511958d5491a51daa9234a3ba21b6b03aa23eb1b6a232b1aa9234a3ba21b6b03aa23eb1b6a232b1d7cf94ffcdffd7cfddcfd7ff5dc7dffdd7cf94ffcdffd7cfddcfd7ff5dc7dffd2800202200202802200228202000282228002022002028022002282020002822e886dac0ea88fac6da88cac6aa48d28ee886dac0ea88fac6da88cac6aa48d28ee886dac0ea88fac6da88cac6aa48d28ee886dac0ea88fac6da88cac6aa48d28e34a3ba21b6b03aa23eb1b6a232b1aa9234a3ba21b6b03aa23eb1b6a232b1aa9211f58db511958d5491a51dd10db581d511f58db511958d5491a51dd10db581d5f7ff7fffff7fff6fffffff7fffffff7df7ff7fffff7fff6fffffff7fffffff7d73f5ffd771f7ff75f3e53ff37ff5f3f773f5ffd771f7ff75f3e53ff37ff5f3f73e53ff37ff5f3f773f5ffd771f7ff75f3e53ff37ff5f3f773f5ffd771f7ff75f228202000282228002022002028022002282020002822280020220020280220008a0808000a088a00080880080a0088008a0808000a088a00080880080a00880fbeffefffffefffedffffffefffffffefbeffefffffefffedffffffefffffffe
private def M2 : ℕ := 0x771f7ff75f3e53ff37ff5f3f773f5ffd771f7ff75f3e53ff37ff5f3f773f5ffd0202802200228202000282228002022002028022002282020002822280020220aa23eb1b6a232b1aa9234a3ba21b6b03aa23eb1b6a232b1aa9234a3ba21b6b03fefffffffefbeffefffffefffedffffffefffffffefbeffefffffefffedffffffffdf7dffdfffffdfffdbffffffdfffffffdf7dffdfffffdfffdbffffffdffffe53ff37ff5f3f773f5ffd771f7ff75f3e53ff37ff5f3f773f5ffd771f7ff75f3ff9bffaf9fbb9faffebb8fbffbaf9f29ff9bffaf9fbb9faffebb8fbffbaf9f291a51dd10db581d511f58db511958d5491a51dd10db581d511f58db511958d54901011001014011001141010001411140010110010140110011410100014111400a088a00080880080a0088008a0808000a088a00080880080a0088008a080800aa9234a3ba21b6b03aa23eb1b6a232b1aa9234a3ba21b6b03aa23eb1b6a232b1ffbaf9f29ff9bffaf9fbb9faffebb8fbffbaf9f29ff9bffaf9fbb9faffebb8fbdd10db581d511f58db511958d5491a51dd10db581d511f58db511958d5491a5111958d5491a51dd10db581d511f58db511958d5491a51dd10db581d511f58db50014111400101100101401100114101000141114001011001014011001141010cfd7ff5dc7dffdd7cf94ffcdffd7cfddcfd7ff5dc7dffdd7cf94ffcdffd7cfdd0228202000282228002022002028022002282020002822280020220020280220affebb8fbffbaf9f29ff9bffaf9fbb9faffebb8fbffbaf9f29ff9bffaf9fbb9fac0ea88fac6da88cac6aa48d28ee886dac0ea88fac6da88cac6aa48d28ee886d
private def M3 : ℕ := 0x11f58db511958d5491a51dd10db581d511f58db511958d5491a51dd10db581d5ffffffffffffffffffffffefffffffffffffffffffffffffffffffefffffffffa232b1aa9234a3ba21b6b03aa23eb1b6a232b1aa9234a3ba21b6b03aa23eb1b60220020280220022820200028222800202200202802200228202000282228002ffff7fff6fffffff7fffffff7df7ff7fffff7fff6fffffff7fffffff7df7ff7faffebb8fbffbaf9f29ff9bffaf9fbb9faffebb8fbffbaf9f29ff9bffaf9fbb9f37ff5f3f773f5ffd771f7ff75f3e53ff37ff5f3f773f5ffd771f7ff75f3e53ffa0808000a088a00080880080a0088008a0808000a088a00080880080a0088008dac0ea88fac6da88cac6aa48d28ee886dac0ea88fac6da88cac6aa48d28ee886fbaf9f29ff9bffaf9fbb9faffebb8fbffbaf9f29ff9bffaf9fbb9faffebb8fbfcac6aa48d28ee886dac0ea88fac6da88cac6aa48d28ee886dac0ea88fac6da88f29ff9bffaf9fbb9faffebb8fbffbaf9f29ff9bffaf9fbb9faffebb8fbffbaf9ff7fffffff7df7ff7fffff7fff6fffffff7fffffff7df7ff7fffff7fff6fffff1f58db511958d5491a51dd10db581d511f58db511958d5491a51dd10db581d516da88cac6aa48d28ee886dac0ea88fac6da88cac6aa48d28ee886dac0ea88fac0a0088008a0808000a088a00080880080a0088008a0808000a088a000808800811958d5491a51dd10db581d511f58db511958d5491a51dd10db581d511f58db5ebffaee3effeebe7ca7fe6ffebe7eee7ebffaee3effeebe7ca7fe6ffebe7eee77fffffff7df7ff7fffff7fff6fffffff7fffffff7df7ff7fffff7fff6fffffff
private def M4 : ℕ := 0x4694774436d6075447d636d4465635524694774436d6075447d636d446563552ffffffdf7dffdfffffdfffdbffffffdfffffffdf7dffdfffffdfffdbffffffdf88fac6da88cac6aa48d28ee886dac0ea88fac6da88cac6aa48d28ee886dac0ea0014111400101100101401100114101000141114001011001014011001141010b1aa9234a3ba21b6b03aa23eb1b6a232b1aa9234a3ba21b6b03aa23eb1b6a23210db581d511f58db511958d5491a51dd10db581d511f58db511958d5491a51ddd511f58db511958d5491a51dd10db581d511f58db511958d5491a51dd10db581f29ff9bffaf9fbb9faffebb8fbffbaf9f29ff9bffaf9fbb9faffebb8fbffbaf97fff6fffffff7fffffff7df7ff7fffff7fff6fffffff7fffffff7df7ff7fffff5491a51dd10db581d511f58db511958d5491a51dd10db581d511f58db511958dfbb9faffebb8fbffbaf9f29ff9bffaf9fbb9faffebb8fbffbaf9f29ff9bffaf9ffbaf9f29ff9bffaf9fbb9faffebb8fbffbaf9f29ff9bffaf9fbb9faffebb8fb65635524694774436d6075447d636d4465635524694774436d6075447d636d44e886dac0ea88fac6da88cac6aa48d28ee886dac0ea88fac6da88cac6aa48d28efffffffffffffefffffffffffffffffffffffffffffffeffffffffffffffffffffffdfffdbffffffdfffffffdf7dffdfffffdfffdbffffffdfffffffdf7dffdf100101401100114101000141114001011001014011001141010001411140010188cac6aa48d28ee886dac0ea88fac6da88cac6aa48d28ee886dac0ea88fac6da1f7ff75f3e53ff37ff5f3f773f5ffd771f7ff75f3e53ff37ff5f3f773f5ffd77

private def G1 : List ℕ := [73979, 74215, 74223, 74239, 74471, 74479, 74491, 74495, 74719, 74751, 74983, 74991, 75003, 75007, 75231, 75239, 75263, 75503, 75519]
private def G2 : List ℕ := [75771, 75775, 76007, 76015, 76027, 76031, 76255, 76287, 76519, 76527, 76539, 76543, 76799, 77031, 77039, 77051, 77055, 77295, 77311]
private def G3 : List ℕ := [77551, 77567, 90363, 90591, 90599, 90607, 90623, 90855, 90863, 90875, 90879, 91103, 91375, 91391, 91615, 91631, 91647, 92159, 92391]
private def G4 : List ℕ := [92399, 92411, 92415, 92639, 92671, 92903, 92911, 92923, 92927, 93167, 93183, 93423, 93435, 93679, 93695, 93927, 93935, 93951, 106747]

private lemma list_part : ([73979, 74215, 74223, 74239, 74471, 74479, 74491, 74495, 74719, 74751, 74983, 74991, 75003, 75007, 75231, 75239, 75263, 75503, 75519, 75771, 75775, 76007, 76015, 76027, 76031, 76255, 76287, 76519, 76527, 76539, 76543, 76799, 77031, 77039, 77051, 77055, 77295, 77311, 77551, 77567, 90363, 90591, 90599, 90607, 90623, 90855, 90863, 90875, 90879, 91103, 91375, 91391, 91615, 91631, 91647, 92159, 92391, 92399, 92411, 92415, 92639, 92671, 92903, 92911, 92923, 92927, 93167, 93183, 93423, 93435, 93679, 93695, 93927, 93935, 93951, 106747] : List ℕ) = G1 ++ G2 ++ G3 ++ G4 := rfl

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

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a002450_R1_H2_R1_H4_R1_H3_R1.H3 := by
  intro h1 h2 h3 h4 n hn hodd hmem
  rw [list_part] at hmem
  simp only [List.mem_append] at hmem
  rcases hmem with ((m1 | m2) | m3) | m4
  · exact solve_group hn hodd m1 groups_ok.1 h1
  · exact solve_group hn hodd m2 groups_ok.2.1 h2
  · exact solve_group hn hodd m3 groups_ok.2.2.1 h3
  · exact solve_group hn hodd m4 groups_ok.2.2.2 h4

end OMA.R_oeis_a002450_R1_H2_R1_H4_R1_H3_R1_H3_R1
