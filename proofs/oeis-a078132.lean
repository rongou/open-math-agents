import OMAStatements.S_oeis_a078132

/-!
Credit to @gaudinfrederic and @xor2k for the prior proofs. This version checks
the same progression with cube residues and their pair sums modulo 819.
-/

private def cubes : List ℕ :=
  [1,8,27,64,90,99,118,125,181,190,216,307,343,512,559,603,629,638,694,701,720,729,755,792,811,818]

-- The set bits are the 184 possible residues of a pair of cubes.
private def pairMask : ℕ := 908190299017378727087947154168959983005060011921616321678667855150203139044972810911242539471559465435488664272633413077168838644014287824439420436509463071314827150877222520174766148629285524884475736786377803146371963287795553066706572317098629

set_option maxRecDepth 10000 in
set_option maxHeartbeats 12000000 in
private theorem cube_mem {p : ℕ} (prime : p.Prime) : p^3%819 ∈ cubes := by
  have table : ∀ r : Fin 819,
      (r.val % 7 ≠ 0 ∧ r.val % 13 ≠ 0 ∨ r.val = 7 ∨ r.val = 13) → r.val^3%819 ∈ cubes := by
    decide +kernel
  rw [Nat.pow_mod]
  apply table ⟨p%819, Nat.mod_lt _ (by decide)⟩
  change p%819%7 ≠ 0 ∧ p%819%13 ≠ 0 ∨ p%819 = 7 ∨ p%819 = 13
  rw [Nat.mod_mod_of_dvd _ (by decide : 7 ∣ 819), Nat.mod_mod_of_dvd _ (by decide : 13 ∣ 819)]
  by_cases seven : p = 7
  · simp [seven]
  by_cases thirteen : p = 13
  · simp [thirteen]
  exact Or.inl ⟨fun z => seven ((Nat.dvd_prime_two_le prime (by decide)).mp (Nat.dvd_of_mod_eq_zero z)).symm,
    fun z => thirteen ((Nat.dvd_prime_two_le prime (by decide)).mp (Nat.dvd_of_mod_eq_zero z)).symm⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 12000000 in
private theorem mask_pair {a b : ℕ} (pa : a.Prime) (pb : b.Prime) :
    pairMask.testBit ((a^3+b^3)%819) = true := by
  have table : ∀ u ∈ cubes, ∀ v ∈ cubes, pairMask.testBit ((u+v)%819) = true := by
    decide +kernel
  rw [Nat.add_mod]
  exact table _ (cube_mem pa) _ (cube_mem pb)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 12000000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a078132.main) := by
  rintro ⟨N,h⟩
  let n := 1638*(N+1)+1058
  have cut : n % 9 = 5 := by dsimp [n]; omega
  obtain ⟨l,len,primes,total⟩ := h n (by dsimp [n]; omega) ⟨819*(N+1)+529, by dsimp [n]; omega⟩
    (Or.inr (Or.inr (Or.inr (Or.inl cut))))
  obtain ⟨a,b,c,d,rfl⟩ := List.length_eq_four.mp len
  let u := (a^3+b^3)%819
  let v := (c^3+d^3)%819
  have uOn : pairMask.testBit u = true := mask_pair (primes a (by simp)).1 (primes b (by simp)).1
  have vOn : pairMask.testBit v = true := mask_pair (primes c (by simp)).1 (primes d (by simp)).1
  have uBound : u < 819 := Nat.mod_lt _ (by decide)
  have vBound : v < 819 := Nat.mod_lt _ (by decide)
  have uv : (u+v)%819 = 239 := by
    have sum : (a^3+b^3)+(c^3+d^3) = n := by simpa [add_assoc] using total
    dsimp [u,v]
    rw [← Nat.add_mod, sum]
    dsimp [n]
    omega
  have table : ∀ r : Fin 819, pairMask.testBit r.val = true →
      pairMask.testBit ((1058-r.val)%819) = false := by decide +kernel
  have complement : (1058-u)%819 = v := by omega
  exact Bool.noConfusion (vOn.symm.trans (complement ▸ table ⟨u,uBound⟩ uOn))
