import OMAReductions.R_oeis_a002450_R1_H2_R1_H4_R1_H1_R1

/-!
Reduction oeis-a002450.R1.H2.R1.H4.R1.H1.R1.H2.R1 of step H2 of oeis-a002450.R1.H2.R1.H4.R1.H1.R1
(70 Collatz residue classes modulo 131072 = 2^17).

Lifts each class 8 bits to 17920 classes modulo 2^25 = 33554432, certifies 9124 classes
(50.92% eliminated) whose accelerated Collatz trajectory stays affine and drops strictly below its
starting value within at most 25 accelerated steps, and partitions the 8796 surviving classes
across H1..H4 via Nat.testBit.
-/

namespace OMA.R_oeis_a002450_R1_H2_R1_H4_R1_H1_R1_H2_R1

open OMA.S_oeis_a002450 Function

def H1 : Prop := ∀ n : ℕ, 1 < n → n % 2 = 1 →
  n % 131072 ∈ ([33019, 33247, 33263, 33279, 33511, 33519, 33535, 33759, 33775, 33791, 34023, 34031, 34047, 34279, 34287, 34303, 34559, 34811] : List ℕ) →
  (0xfaf9fbb9faffebb8fbffbaf9f29ff9bffaf9fbb9faffebb8fbffbaf9f29ff9bfebffaee3effeebe7ca7fe6ffebe7eee7ebffaee3effeebe7ca7fe6ffebe7eee710011410100014111400101100101401100114101000141114001011001014010a088a00080880080a0088008a0808000a088a00080880080a0088008a0808001f7ff75f3e53ff37ff5f3f773f5ffd771f7ff75f3e53ff37ff5f3f773f5ffd77ffbfffffffbefbffbfffffbfffb7ffffffbfffffffbefbffbfffffbfffb7ffff32b1aa9234a3ba21b6b03aa23eb1b6a232b1aa9234a3ba21b6b03aa23eb1b6a28cac6aa48d28ee886dac0ea88fac6da88cac6aa48d28ee886dac0ea88fac6da8ff9bffaf9fbb9faffebb8fbffbaf9f29ff9bffaf9fbb9faffebb8fbffbaf9f2908a0808000a088a00080880080a0088008a0808000a088a00080880080a008804694774436d6075447d636d4465635524694774436d6075447d636d446563552004044004050044004504040005044500040440040500440045040400050445081d511f58db511958d5491a51dd10db581d511f58db511958d5491a51dd10db50050445000404400405004400450404000504450004044004050044004504040ffbaf9f29ff9bffaf9fbb9faffebb8fbffbaf9f29ff9bffaf9fbb9faffebb8fb436d6075447d636d4465635524694774436d6075447d636d4465635524694774b1b6a232b1aa9234a3ba21b6b03aa23eb1b6a232b1aa9234a3ba21b6b03aa23e6b03aa23eb1b6a232b1aa9234a3ba21b6b03aa23eb1b6a232b1aa9234a3ba21b : ℕ).testBit (([33019, 33247, 33263, 33279, 33511, 33519, 33535, 33759, 33775, 33791, 34023, 34031, 34047, 34279, 34287, 34303, 34559, 34811] : List ℕ).idxOf (n % 131072) * 256 + n / 131072 % 256) = true →
  ∃ k : ℕ, collatz^[k] n < n

def H2 : Prop := ∀ n : ℕ, 1 < n → n % 2 = 1 →
  n % 131072 ∈ ([34815, 35055, 35295, 35303, 35327, 35559, 35823, 35839, 36079, 36091, 36095, 36335, 36351, 36583, 36591, 36607, 49391, 49403] : List ℕ) →
  (0x282228002022002028022002282020002822280020220020280220022820201141010001411140010110010140110011410100014111400101100101401106a232b1aa9234a3ba21b6b03aa23eb1b6a232b1aa9234a3ba21b6b03aa23eb1ba51dd10db581d511f58db511958d5491a51dd10db581d511f58db511958d5491694774436d6075447d636d4465635524694774436d6075447d636d4465635524faffebb8fbffbaf9f29ff9bffaf9fbb9faffebb8fbffbaf9f29ff9bffaf9fbb95524694774436d6075447d636d4465635524694774436d6075447d636d4465637eee7ebffaee3effeebe7ca7fe6ffebe7eee7ebffaee3effeebe7ca7fe6ffebe234a3ba21b6b03aa23eb1b6a232b1aa9234a3ba21b6b03aa23eb1b6a232b1aa9aa9234a3ba21b6b03aa23eb1b6a232b1aa9234a3ba21b6b03aa23eb1b6a232b16dac0ea88fac6da88cac6aa48d28ee886dac0ea88fac6da88cac6aa48d28ee8836d4465635524694774436d6075447d636d4465635524694774436d6075447d6445000404400405004400450404000504450004044004050044004504040005048d28ee886dac0ea88fac6da88cac6aa48d28ee886dac0ea88fac6da88cac6aa581d511f58db511958d5491a51dd10db581d511f58db511958d5491a51dd10dbbffffffdfffffffdf7dffdfffffdfffdbffffffdfffffffdf7dffdfffffdfffdb03aa23eb1b6a232b1aa9234a3ba21b6b03aa23eb1b6a232b1aa9234a3ba21b6a88cac6aa48d28ee886dac0ea88fac6da88cac6aa48d28ee886dac0ea88fac6d : ℕ).testBit (([34815, 35055, 35295, 35303, 35327, 35559, 35823, 35839, 36079, 36091, 36095, 36335, 36351, 36583, 36591, 36607, 49391, 49403] : List ℕ).idxOf (n % 131072) * 256 + n / 131072 % 256) = true →
  ∃ k : ℕ, collatz^[k] n < n

def H3 : Prop := ∀ n : ℕ, 1 < n → n % 2 = 1 →
  n % 131072 ∈ ([49647, 49663, 49895, 49903, 49919, 50159, 50175, 50415, 50427, 50431, 50655, 50671, 50687, 50919, 50927, 50943, 51195] : List ℕ) →
  (0xebffaee3effeebe7ca7fe6ffebe7eee7ebffaee3effeebe7ca7fe6ffebe7eee7bffbaf9f29ff9bffaf9fbb9faffebb8fbffbaf9f29ff9bffaf9fbb9faffebb8f5491a51dd10db581d511f58db511958d5491a51dd10db581d511f58db511958d6b03aa23eb1b6a232b1aa9234a3ba21b6b03aa23eb1b6a232b1aa9234a3ba21bf58db511958d5491a51dd10db581d511f58db511958d5491a51dd10db581d511aa48d28ee886dac0ea88fac6da88cac6aa48d28ee886dac0ea88fac6da88cac6f58db511958d5491a51dd10db581d511f58db511958d5491a51dd10db581d51175447d636d4465635524694774436d6075447d636d4465635524694774436d601aa9234a3ba21b6b03aa23eb1b6a232b1aa9234a3ba21b6b03aa23eb1b6a232bffffbefbffbfffffbfffb7ffffffbfffffffbefbffbfffffbfffb7ffffffbfff7eee7ebffaee3effeebe7ca7fe6ffebe7eee7ebffaee3effeebe7ca7fe6ffebe47d636d4465635524694774436d6075447d636d4465635524694774436d60754774436d6075447d636d4465635524694774436d6075447d636d44656355246940141114001011001014011001141010001411140010110010140110011410100232b1aa9234a3ba21b6b03aa23eb1b6a232b1aa9234a3ba21b6b03aa23eb1b6a7fe6ffebe7eee7ebffaee3effeebe7ca7fe6ffebe7eee7ebffaee3effeebe7caefbffbfffffbfffb7ffffffbfffffffbefbffbfffffbfffb7ffffffbfffffffb : ℕ).testBit (([49647, 49663, 49895, 49903, 49919, 50159, 50175, 50415, 50427, 50431, 50655, 50671, 50687, 50919, 50927, 50943, 51195] : List ℕ).idxOf (n % 131072) * 256 + n / 131072 % 256) = true →
  ∃ k : ℕ, collatz^[k] n < n

def H4 : Prop := ∀ n : ℕ, 1 < n → n % 2 = 1 →
  n % 131072 ∈ ([51199, 51439, 51679, 51687, 51695, 51711, 51943, 51963, 52207, 52223, 52455, 52463, 52475, 52479, 52719, 52975, 52991] : List ℕ) →
  (0x2200202802200228202000282228002022002028022002282020002822280020011410100014111400101100101401100114101000141114001011001014011fbfffffffbefbffbfffffbfffb7ffffffbfffffffbefbffbfffffbfffb7fffffebb8fbffbaf9f29ff9bffaf9fbb9faffebb8fbffbaf9f29ff9bffaf9fbb9faff2200228202000282228002022002028022002282020002822280020220020280e886dac0ea88fac6da88cac6aa48d28ee886dac0ea88fac6da88cac6aa48d28e400405004400450404000504450004044004050044004504040005044500040408000a088a00080880080a0088008a0808000a088a00080880080a0088008a08040440040500440045040400050445000404400405004400450404000504450022002028022002282020002822280020220020280220022820200028222800204694774436d6075447d636d4465635524694774436d6075447d636d446563552effefffffefffedffffffefffffffefbeffefffffefffedffffffefffffffefb005044500040440040500440045040400050445000404400405004400450404000141114001011001014011001141010001411140010110010140110011410101b6b03aa23eb1b6a232b1aa9234a3ba21b6b03aa23eb1b6a232b1aa9234a3ba2ffb7ffffffbfffffffbefbffbfffffbfffb7ffffffbfffffffbefbffbfffffbfffffffefbeffefffffefffedffffffefffffffefbeffefffffefffedffffffef : ℕ).testBit (([51199, 51439, 51679, 51687, 51695, 51711, 51943, 51963, 52207, 52223, 52455, 52463, 52475, 52479, 52719, 52975, 52991] : List ℕ).idxOf (n % 131072) * 256 + n / 131072 % 256) = true →
  ∃ k : ℕ, collatz^[k] n < n

section Helpers

private def M1 : ℕ := 0xfaf9fbb9faffebb8fbffbaf9f29ff9bffaf9fbb9faffebb8fbffbaf9f29ff9bfebffaee3effeebe7ca7fe6ffebe7eee7ebffaee3effeebe7ca7fe6ffebe7eee710011410100014111400101100101401100114101000141114001011001014010a088a00080880080a0088008a0808000a088a00080880080a0088008a0808001f7ff75f3e53ff37ff5f3f773f5ffd771f7ff75f3e53ff37ff5f3f773f5ffd77ffbfffffffbefbffbfffffbfffb7ffffffbfffffffbefbffbfffffbfffb7ffff32b1aa9234a3ba21b6b03aa23eb1b6a232b1aa9234a3ba21b6b03aa23eb1b6a28cac6aa48d28ee886dac0ea88fac6da88cac6aa48d28ee886dac0ea88fac6da8ff9bffaf9fbb9faffebb8fbffbaf9f29ff9bffaf9fbb9faffebb8fbffbaf9f2908a0808000a088a00080880080a0088008a0808000a088a00080880080a008804694774436d6075447d636d4465635524694774436d6075447d636d446563552004044004050044004504040005044500040440040500440045040400050445081d511f58db511958d5491a51dd10db581d511f58db511958d5491a51dd10db50050445000404400405004400450404000504450004044004050044004504040ffbaf9f29ff9bffaf9fbb9faffebb8fbffbaf9f29ff9bffaf9fbb9faffebb8fb436d6075447d636d4465635524694774436d6075447d636d4465635524694774b1b6a232b1aa9234a3ba21b6b03aa23eb1b6a232b1aa9234a3ba21b6b03aa23e6b03aa23eb1b6a232b1aa9234a3ba21b6b03aa23eb1b6a232b1aa9234a3ba21b
private def M2 : ℕ := 0x282228002022002028022002282020002822280020220020280220022820201141010001411140010110010140110011410100014111400101100101401106a232b1aa9234a3ba21b6b03aa23eb1b6a232b1aa9234a3ba21b6b03aa23eb1ba51dd10db581d511f58db511958d5491a51dd10db581d511f58db511958d5491694774436d6075447d636d4465635524694774436d6075447d636d4465635524faffebb8fbffbaf9f29ff9bffaf9fbb9faffebb8fbffbaf9f29ff9bffaf9fbb95524694774436d6075447d636d4465635524694774436d6075447d636d4465637eee7ebffaee3effeebe7ca7fe6ffebe7eee7ebffaee3effeebe7ca7fe6ffebe234a3ba21b6b03aa23eb1b6a232b1aa9234a3ba21b6b03aa23eb1b6a232b1aa9aa9234a3ba21b6b03aa23eb1b6a232b1aa9234a3ba21b6b03aa23eb1b6a232b16dac0ea88fac6da88cac6aa48d28ee886dac0ea88fac6da88cac6aa48d28ee8836d4465635524694774436d6075447d636d4465635524694774436d6075447d6445000404400405004400450404000504450004044004050044004504040005048d28ee886dac0ea88fac6da88cac6aa48d28ee886dac0ea88fac6da88cac6aa581d511f58db511958d5491a51dd10db581d511f58db511958d5491a51dd10dbbffffffdfffffffdf7dffdfffffdfffdbffffffdfffffffdf7dffdfffffdfffdb03aa23eb1b6a232b1aa9234a3ba21b6b03aa23eb1b6a232b1aa9234a3ba21b6a88cac6aa48d28ee886dac0ea88fac6da88cac6aa48d28ee886dac0ea88fac6d
private def M3 : ℕ := 0xebffaee3effeebe7ca7fe6ffebe7eee7ebffaee3effeebe7ca7fe6ffebe7eee7bffbaf9f29ff9bffaf9fbb9faffebb8fbffbaf9f29ff9bffaf9fbb9faffebb8f5491a51dd10db581d511f58db511958d5491a51dd10db581d511f58db511958d6b03aa23eb1b6a232b1aa9234a3ba21b6b03aa23eb1b6a232b1aa9234a3ba21bf58db511958d5491a51dd10db581d511f58db511958d5491a51dd10db581d511aa48d28ee886dac0ea88fac6da88cac6aa48d28ee886dac0ea88fac6da88cac6f58db511958d5491a51dd10db581d511f58db511958d5491a51dd10db581d51175447d636d4465635524694774436d6075447d636d4465635524694774436d601aa9234a3ba21b6b03aa23eb1b6a232b1aa9234a3ba21b6b03aa23eb1b6a232bffffbefbffbfffffbfffb7ffffffbfffffffbefbffbfffffbfffb7ffffffbfff7eee7ebffaee3effeebe7ca7fe6ffebe7eee7ebffaee3effeebe7ca7fe6ffebe47d636d4465635524694774436d6075447d636d4465635524694774436d60754774436d6075447d636d4465635524694774436d6075447d636d44656355246940141114001011001014011001141010001411140010110010140110011410100232b1aa9234a3ba21b6b03aa23eb1b6a232b1aa9234a3ba21b6b03aa23eb1b6a7fe6ffebe7eee7ebffaee3effeebe7ca7fe6ffebe7eee7ebffaee3effeebe7caefbffbfffffbfffb7ffffffbfffffffbefbffbfffffbfffb7ffffffbfffffffb
private def M4 : ℕ := 0x2200202802200228202000282228002022002028022002282020002822280020011410100014111400101100101401100114101000141114001011001014011fbfffffffbefbffbfffffbfffb7ffffffbfffffffbefbffbfffffbfffb7fffffebb8fbffbaf9f29ff9bffaf9fbb9faffebb8fbffbaf9f29ff9bffaf9fbb9faff2200228202000282228002022002028022002282020002822280020220020280e886dac0ea88fac6da88cac6aa48d28ee886dac0ea88fac6da88cac6aa48d28e400405004400450404000504450004044004050044004504040005044500040408000a088a00080880080a0088008a0808000a088a00080880080a0088008a08040440040500440045040400050445000404400405004400450404000504450022002028022002282020002822280020220020280220022820200028222800204694774436d6075447d636d4465635524694774436d6075447d636d446563552effefffffefffedffffffefffffffefbeffefffffefffedffffffefffffffefb005044500040440040500440045040400050445000404400405004400450404000141114001011001014011001141010001411140010110010140110011410101b6b03aa23eb1b6a232b1aa9234a3ba21b6b03aa23eb1b6a232b1aa9234a3ba2ffb7ffffffbfffffffbefbffbfffffbfffb7ffffffbfffffffbefbffbfffffbfffffffefbeffefffffefffedffffffefffffffefbeffefffffefffedffffffef

private def G1 : List ℕ := [33019, 33247, 33263, 33279, 33511, 33519, 33535, 33759, 33775, 33791, 34023, 34031, 34047, 34279, 34287, 34303, 34559, 34811]
private def G2 : List ℕ := [34815, 35055, 35295, 35303, 35327, 35559, 35823, 35839, 36079, 36091, 36095, 36335, 36351, 36583, 36591, 36607, 49391, 49403]
private def G3 : List ℕ := [49647, 49663, 49895, 49903, 49919, 50159, 50175, 50415, 50427, 50431, 50655, 50671, 50687, 50919, 50927, 50943, 51195]
private def G4 : List ℕ := [51199, 51439, 51679, 51687, 51695, 51711, 51943, 51963, 52207, 52223, 52455, 52463, 52475, 52479, 52719, 52975, 52991]

private lemma list_part : ([33019, 33247, 33263, 33279, 33511, 33519, 33535, 33759, 33775, 33791, 34023, 34031, 34047, 34279, 34287, 34303, 34559, 34811, 34815, 35055, 35295, 35303, 35327, 35559, 35823, 35839, 36079, 36091, 36095, 36335, 36351, 36583, 36591, 36607, 49391, 49403, 49647, 49663, 49895, 49903, 49919, 50159, 50175, 50415, 50427, 50431, 50655, 50671, 50687, 50919, 50927, 50943, 51195, 51199, 51439, 51679, 51687, 51695, 51711, 51943, 51963, 52207, 52223, 52455, 52463, 52475, 52479, 52719, 52975, 52991] : List ℕ) = G1 ++ G2 ++ G3 ++ G4 := rfl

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

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a002450_R1_H2_R1_H4_R1_H1_R1.H2 := by
  intro h1 h2 h3 h4 n hn hodd hmem
  rw [list_part] at hmem
  simp only [List.mem_append] at hmem
  rcases hmem with ((m1 | m2) | m3) | m4
  · exact solve_group hn hodd m1 groups_ok.1 h1
  · exact solve_group hn hodd m2 groups_ok.2.1 h2
  · exact solve_group hn hodd m3 groups_ok.2.2.1 h3
  · exact solve_group hn hodd m4 groups_ok.2.2.2 h4

end OMA.R_oeis_a002450_R1_H2_R1_H4_R1_H1_R1_H2_R1
