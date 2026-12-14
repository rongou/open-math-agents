import OMAReductions.R_oeis_a113890_R1_H1_R1

/-!
# Prime prefixes with suffix 503

For k copies of the digit eight the candidate N satisfies 9*N+3473=8000*10^k.
The seven primes 3, 7, 11, 13, 17, 31 and 61 leave exactly 28 classes modulo
240. All surviving classes consist of multiples of six. The finite certificates
exclude every positive k through 2048 by a proper divisor or a base-two Fermat witness.
Thus the remaining question has an equivalent cubic form. The binary-power
argument follows the Lucas checker in the incorporated parent reduction.
Source of the sequence: https://oeis.org/A113890
-/
namespace OMA.R_oeis_a113890_R1_H1_R1_H2_R1
open OMA.S_oeis_a113890

/-- The prefix identity and the finite and periodic exclusions. -/
def H1 : Prop :=
  (∀ k : ℕ, 9*prefixed k 503+3473=8000*10^k) ∧
  ∀ k : ℕ, 0<k → (prefixed k 503).Prime → 2048<k ∧ k%240 ∈ ([0,12,18,30,36,42,48,60,66,72,78,90,96,108,120,126,132,138,156,162,168,180,186,192,210,216,222,228] : List ℕ)

/-- A prime on the remaining cubic progression, in one of its permitted residue classes. -/
def H2 : Prop := ∃ t p : ℕ, 2048<6*t ∧ (6*t)%240 ∈ ([0,12,18,30,36,42,48,60,66,72,78,90,96,108,120,126,132,138,156,162,168,180,186,192,210,216,222,228] : List ℕ) ∧
  p.Prime ∧ 9*p+3473=(20*100^t)^3


theorem formula (k : ℕ) : 9 * prefixed k 503 + 3473 = 8000 * 10^k := by
  have hp : 0 < 10^k := pow_pos (by decide) _
  have hr : 10^k % 9 = 1 := by
    have h := Nat.ModEq.pow k (by decide : 10 ≡ 1 [MOD 9])
    simpa [Nat.ModEq] using h
  have digits : (Nat.digits 10 503).length = 3 := by decide +kernel
  unfold prefixed
  rw [digits]
  omega

theorem period (k : ℕ) : prefixed k 503 ≡ prefixed (k%240) 503 [MOD 96537441] := by
  have tick : 10^240 ≡ 1 [MOD 9*96537441] := by decide +kernel
  have exp : 10^k ≡ 10^(k%240) [MOD 9*96537441] := by
    calc
      10^k = 10^(k%240) * (10^240)^(k/240) := by
        rw [← pow_mul,← pow_add,Nat.mod_add_div]
      _ ≡ 10^(k%240) * 1^(k/240) [MOD 9*96537441] := (tick.pow _).mul_left _
      _ = _ := by simp
  have both : 9*prefixed k 503+3473 ≡ 9*prefixed (k%240) 503+3473 [MOD 9*96537441] := by
    rw [formula,formula]
    exact exp.mul_left _
  exact Nat.ModEq.mul_left_cancel' (by decide : 9 ≠ 0) (both.add_right_cancel' _)

theorem residues {k : ℕ} (hp : (prefixed k 503).Prime) :
    k % 240 ∈ ([0,12,18,30,36,42,48,60,66,72,78,90,96,108,120,126,132,138,156,162,168,180,186,192,210,216,222,228] : List ℕ) := by
  let n := prefixed k 503
  have lower : 503 ≤ n := by simp [n,prefixed]
  have small (p : ℕ) (hpos : 0<p) (hlt : p<503) : n.Coprime p :=
    hp.coprime_iff_not_dvd.mpr (fun h => (by omega : ¬n≤p) (Nat.le_of_dvd hpos h))
  have ok : n.Coprime (3*7*11*13*17*31*61) := by
    simp only [Nat.coprime_mul_iff_right]
    exact ⟨⟨⟨⟨⟨⟨small _ (by decide) (by decide),small _ (by decide) (by decide)⟩,
      small _ (by decide) (by decide)⟩,small _ (by decide) (by decide)⟩,
      small _ (by decide) (by decide)⟩,small _ (by decide) (by decide)⟩,small _ (by decide) (by decide)⟩
  have cop : (prefixed (k%240) 503).Coprime 96537441 := (period k).gcd_eq.symm.trans ok
  have table : ∀ r : Fin 240, (prefixed r 503).Coprime 96537441 →
      r.val ∈ ([0,12,18,30,36,42,48,60,66,72,78,90,96,108,120,126,132,138,156,162,168,180,186,192,210,216,222,228] : List ℕ) := by decide +kernel
  exact table ⟨k%240,Nat.mod_lt _ (by decide)⟩ cop


/-- The list is exact for coprimality with the product of the seven sieve primes. -/
theorem sieve_exact (k : ℕ) : (prefixed k 503).Coprime 96537441 ↔ k%240 ∈ ([0,12,18,30,36,42,48,60,66,72,78,90,96,108,120,126,132,138,156,162,168,180,186,192,210,216,222,228] : List ℕ) := by
  have table : ∀ j : Fin 240, (prefixed j 503).Coprime 96537441 ↔
      j.val ∈ ([0,12,18,30,36,42,48,60,66,72,78,90,96,108,120,126,132,138,156,162,168,180,186,192,210,216,222,228] : List ℕ) := by decide +kernel
  have part := table ⟨k%240,Nat.mod_lt _ (by decide)⟩
  have eq := (period k).gcd_eq
  constructor
  · intro cop; exact part.mp (eq.symm.trans cop)
  · intro permitted; exact eq.trans (part.mpr permitted)
private lemma binaryPower (p f a e : ℕ) :
    Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun b j => b^j%p)
      (fun _ recur b j =>
        if j = 0 then 1%p
        else if j%2 = 0 then recur (b*b%p) (j/2)
        else b * recur (b*b%p) (j/2) % p) f a e = a^e%p := by
  induction f generalizing a e with
  | zero => rfl
  | succ f ih =>
    dsimp only
    split_ifs with zero even
    · subst e; simp
    · rw [ih, ← Nat.pow_mod, ← pow_two, ← pow_mul]
      congr 2
      omega
    · rw [ih, Nat.mul_mod, Nat.mod_mod, ← Nat.pow_mod, ← Nat.mul_mod, ← pow_two,
        ← pow_mul, ← pow_succ']
      congr 2
      omega


private theorem excluded (d n : ℕ) (ok : (if d=0 then (Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun b j => b^j%n)
      (fun _ recur b j => if j=0 then 1%n else if j%2=0 then recur (b*b%n) (j/2)
        else b*recur (b*b%n) (j/2)%n) (n.log2+1) 2 n) != 2%n else decide (1<d ∧ d<n ∧ n%d=0)) = true) : ¬n.Prime := by
  intro prime
  by_cases zero : d=0
  · subst d
    have : Fact n.Prime := ⟨prime⟩
    have z : ((2^n : ℕ) : ZMod n) = ((2:ℕ) : ZMod n) := by
      simpa only [Nat.cast_pow,Nat.cast_ofNat] using ZMod.pow_card (2 : ZMod n)
    have moduli : 2^n%n=2%n := (ZMod.natCast_eq_natCast_iff' _ _ _).mp z
    have value := (binaryPower n (n.log2+1) 2 n).trans moduli
    rw [if_pos rfl,value] at ok
    simp at ok
  · have evidence : 1<d ∧ d<n ∧ n%d=0 := of_decide_eq_true (by simpa [zero] using ok)
    rcases (Nat.dvd_prime prime).mp (Nat.dvd_of_mod_eq_zero evidence.2.2) with one|eq <;> omega


set_option maxHeartbeats 0 in
private theorem reject_1 {k : ℕ} (lo : 1≤k) (hi : k<257) : ¬(prefixed k 503).Prime := by
  let table := fun j : ℕ => Nat.land (Nat.shiftRight 0x3400070000c000b069a400030003400070000c000b0004400030003400070000c000b0000000030003400070000c000b0007c00030003400070000c000b0000000030003400070000c000b0007400030003400070000c000b0057400030003400070000c000b00a0c00030003400070000c000b0007c00030003400070000c000b0004400030003400070000c000b0000000030003400070000c000b0000000030003400070000c000b0000000030003400070000c000b0007c00030003400070000c000b004e400030003400070000c000b0077c00030003400070000c000b28e7c00030003400070000c000b0004400030003400070000c000b0007c00030003400070000c000b0007400030003400070000c000b00d6400030003400070000c000b119e400030003400070000c000b0ff4c00030003400070000c000b0007c00030003400070000c000b3d26400030003400070000c000b0004400030003400070000c000b0000000030003400070000c000b038d400030003400070000c000b0007c00030003400070000c000b0000000030003400070000c000b115f400030003400070000c000b0179c00030003400070000c000b0031c00030003400070000c000b0004400030003400070000c000b00c4c00030003400070000c000b0000000030003400070000c000b049c400030003400070000c000b0229400030003400070000c000b0007c00030003400070000c000b0000000030003400070000c000b0072400030003400070000c000b0004400030003400070000c000b (18*j)) 262143
  have cert : ∀ j : Fin 256, let d := table j.val
    let n := prefixed (1+j.val) 503
    (if d=0 then (Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun b j => b^j%n)
      (fun _ recur b j => if j=0 then 1%n else if j%2=0 then recur (b*b%n) (j/2)
        else b*recur (b*b%n) (j/2)%n) (n.log2+1) 2 n) != 2%n else decide (1<d ∧ d<n ∧ n%d=0)) = true := by decide +kernel
  let j : Fin 256 := ⟨k-1,by omega⟩
  have eq : 1+j.val=k := by dsimp [j]; omega
  have result := excluded (table j.val) (prefixed (1+j.val) 503) (cert j)
  rwa [eq] at result

set_option maxHeartbeats 0 in
private theorem reject_257 {k : ℕ} (lo : 257≤k) (hi : k<513) : ¬(prefixed k 503).Prime := by
  let table := fun j : ℕ => Nat.land (Nat.shiftRight 0xc000b0000000030003400070000c000b0007c00030003400070000c000b0000000030003400070000c000b0000000030003400070000c000b0004400030003400070000c000b004e400030003400070000c000b0007400030003400070000c000b0072400030003400070000c000b0310400030003400070000c000b0031c00030003400070000c000b4a0b400030003400070000c000b0007c00030003400070000c000b0004400030003400070000c000b000ec00030003400070000c000b0000000030003400070000c000b01ab400030003400070000c000b0007c00030003400070000c000b0000000030003400070000c000b003a400030003400070000c000b0000000030003400070000c000b0004400030003400070000c000b0007c00030003400070000c000b1b26c00030003400070000c000b0000000030003400070000c000b0000000030003400070000c000b00ddc00030003400070000c000b0007c00030003400070000c000b06bcc00030003400070000c000b0004400030003400070000c000b140d400030003400070000c000b0000000030003400070000c000b0007c00030003400070000c000b0746c00030003400070000c000b0187c00030003400070000c000b0007400030003400070000c000b345dc00030003400070000c000b0004400030003400070000c000b0000000030003400070000c000b0115400030003400070000c000b00b5c00030003400070000c000b0000000030003400070000c000b0007c00030003400070000c000b000ec0003 (18*j)) 262143
  have cert : ∀ j : Fin 256, let d := table j.val
    let n := prefixed (257+j.val) 503
    (if d=0 then (Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun b j => b^j%n)
      (fun _ recur b j => if j=0 then 1%n else if j%2=0 then recur (b*b%n) (j/2)
        else b*recur (b*b%n) (j/2)%n) (n.log2+1) 2 n) != 2%n else decide (1<d ∧ d<n ∧ n%d=0)) = true := by decide +kernel
  let j : Fin 256 := ⟨k-257,by omega⟩
  have eq : 257+j.val=k := by dsimp [j]; omega
  have result := excluded (table j.val) (prefixed (257+j.val) 503) (cert j)
  rwa [eq] at result

set_option maxHeartbeats 0 in
private theorem reject_513 {k : ℕ} (lo : 513≤k) (hi : k<769) : ¬(prefixed k 503).Prime := by
  let table := fun j : ℕ => Nat.land (Nat.shiftRight 0x4dc00030003400070000c000b0145c00030003400070000c000b0043400030003400070000c000b0000000030003400070000c000b0007c00030003400070000c000b0000000030003400070000c000b05b3c00030003400070000c000b0004400030003400070000c000b0144400030003400070000c000b0007c00030003400070000c000b0deac00030003400070000c000b0038c00030003400070000c000b1ae1c00030003400070000c000b2935400030003400070000c000b0007c00030003400070000c000b0004400030003400070000c000b0040400030003400070000c000b0025400030003400070000c000b0000000030003400070000c000b0007c00030003400070000c000b0000000030003400070000c000b0007400030003400070000c000b174f400030003400070000c000b0004400030003400070000c000b0007c00030003400070000c000b01a7400030003400070000c000b0000000030003400070000c000b000ec00030003400070000c000b10e4c00030003400070000c000b0007c00030003400070000c000b0000000030003400070000c000b0004400030003400070000c000b014bc00030003400070000c000b0000000030003400070000c000b0007c00030003400070000c000b0007400030003400070000c000b032ec00030003400070000c000b0059c00030003400070000c000b28fc400030003400070000c000b0004400030003400070000c000b0000000030003400070000c000b0000000030003400070000c000b000000003000340007 (18*j)) 262143
  have cert : ∀ j : Fin 256, let d := table j.val
    let n := prefixed (513+j.val) 503
    (if d=0 then (Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun b j => b^j%n)
      (fun _ recur b j => if j=0 then 1%n else if j%2=0 then recur (b*b%n) (j/2)
        else b*recur (b*b%n) (j/2)%n) (n.log2+1) 2 n) != 2%n else decide (1<d ∧ d<n ∧ n%d=0)) = true := by decide +kernel
  let j : Fin 256 := ⟨k-513,by omega⟩
  have eq : 513+j.val=k := by dsimp [j]; omega
  have result := excluded (table j.val) (prefixed (513+j.val) 503) (cert j)
  rwa [eq] at result

set_option maxHeartbeats 0 in
private theorem reject_769 {k : ℕ} (lo : 769≤k) (hi : k<1025) : ¬(prefixed k 503).Prime := by
  let table := fun j : ℕ => Nat.land (Nat.shiftRight 0x3400070000c000b0000000030003400070000c000b0004400030003400070000c000b0000000030003400070000c000b00b5c00030003400070000c000b00fd400030003400070000c000b96c0400030003400070000c000b0007c00030003400070000c000b0007400030003400070000c000b0000000030003400070000c000b0004400030003400070000c000b3c88c00030003400070000c000b0007c00030003400070000c000b055fc00030003400070000c000b0000000030003400070000c000b0183400030003400070000c000b0000000030003400070000c000b0007c00030003400070000c000b0004400030003400070000c000b0057400030003400070000c000b0000000030003400070000c000b0000000030003400070000c000b0007400030003400070000c000bad83c00030003400070000c000b0000000030003400070000c000b0000000030003400070000c000b0004400030003400070000c000b0007c00030003400070000c000b0000000030003400070000c000b0031c00030003400070000c000b0000000030003400070000c000b005fc00030003400070000c000b0007c00030003400070000c000b059b400030003400070000c000b0004400030003400070000c000b0122c00030003400070000c000b0007400030003400070000c000b0007c00030003400070000c000b0000000030003400070000c000b004e400030003400070000c000b0159400030003400070000c000b000ec00030003400070000c000b0004400030003400070000c000b (18*j)) 262143
  have cert : ∀ j : Fin 256, let d := table j.val
    let n := prefixed (769+j.val) 503
    (if d=0 then (Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun b j => b^j%n)
      (fun _ recur b j => if j=0 then 1%n else if j%2=0 then recur (b*b%n) (j/2)
        else b*recur (b*b%n) (j/2)%n) (n.log2+1) 2 n) != 2%n else decide (1<d ∧ d<n ∧ n%d=0)) = true := by decide +kernel
  let j : Fin 256 := ⟨k-769,by omega⟩
  have eq : 769+j.val=k := by dsimp [j]; omega
  have result := excluded (table j.val) (prefixed (769+j.val) 503) (cert j)
  rwa [eq] at result

set_option maxHeartbeats 0 in
private theorem reject_1025 {k : ℕ} (lo : 1025≤k) (hi : k<1281) : ¬(prefixed k 503).Prime := by
  let table := fun j : ℕ => Nat.land (Nat.shiftRight 0xc000b0000000030003400070000c000b00aac00030003400070000c000b0bca400030003400070000c000b0057400030003400070000c000b0004400030003400070000c000b0031c00030003400070000c000b00a5400030003400070000c000b0000000030003400070000c000b0007400030003400070000c000b0007c00030003400070000c000b0000000030003400070000c000b0767c00030003400070000c000b0004400030003400070000c000b0000000030003400070000c000b0007c00030003400070000c000b04acc00030003400070000c000b022fc00030003400070000c000b0000000030003400070000c000ba169c00030003400070000c000b0007c00030003400070000c000b0004400030003400070000c000b0000000030003400070000c000b0007400030003400070000c000b4df5400030003400070000c000b0007c00030003400070000c000b000ec00030003400070000c000b0000000030003400070000c000b023d400030003400070000c000b0004400030003400070000c000b0007c00030003400070000c000b003a400030003400070000c000b0146c00030003400070000c000b00ee400030003400070000c000b0347c00030003400070000c000b0007c00030003400070000c000b0000000030003400070000c000b0004400030003400070000c000b73d6c00030003400070000c000b0031c00030003400070000c000b0007c00030003400070000c000bb5a0c00030003400070000c000b0000000030003400070000c000b026b40003 (18*j)) 262143
  have cert : ∀ j : Fin 256, let d := table j.val
    let n := prefixed (1025+j.val) 503
    (if d=0 then (Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun b j => b^j%n)
      (fun _ recur b j => if j=0 then 1%n else if j%2=0 then recur (b*b%n) (j/2)
        else b*recur (b*b%n) (j/2)%n) (n.log2+1) 2 n) != 2%n else decide (1<d ∧ d<n ∧ n%d=0)) = true := by decide +kernel
  let j : Fin 256 := ⟨k-1025,by omega⟩
  have eq : 1025+j.val=k := by dsimp [j]; omega
  have result := excluded (table j.val) (prefixed (1025+j.val) 503) (cert j)
  rwa [eq] at result

set_option maxHeartbeats 0 in
private theorem reject_1281 {k : ℕ} (lo : 1281≤k) (hi : k<1537) : ¬(prefixed k 503).Prime := by
  let table := fun j : ℕ => Nat.land (Nat.shiftRight 0x73d2c00030003400070000c000b0000000030003400070000c000b0007c00030003400070000c000b0c87400030003400070000c000b665ec00030003400070000c000b007dc00030003400070000c000b0000000030003400070000c000b0004400030003400070000c000b0000000030003400070000c000b0007400030003400070000c000b000ec00030003400070000c000b3345400030003400070000c000b0007c00030003400070000c000b009ac00030003400070000c000b00ecc00030003400070000c000b0004400030003400070000c000b0040400030003400070000c000b0007c00030003400070000c000b0000000030003400070000c000b3388400030003400070000c000b004e400030003400070000c000b0000000030003400070000c000b0007c00030003400070000c000b0004400030003400070000c000b0000000030003400070000c000b01c2400030003400070000c000b0038c00030003400070000c000b0007c00030003400070000c000b0000000030003400070000c000b0000000030003400070000c000b0000000030003400070000c000b0004400030003400070000c000b0007c00030003400070000c000b0000000030003400070000c000b0000000030003400070000c000b0117400030003400070000c000b0b80c00030003400070000c000b0007400030003400070000c000b0073400030003400070000c000b0004400030003400070000c000b0000000030003400070000c000b17f1400030003400070000c000b0007c0003000340007 (18*j)) 262143
  have cert : ∀ j : Fin 256, let d := table j.val
    let n := prefixed (1281+j.val) 503
    (if d=0 then (Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun b j => b^j%n)
      (fun _ recur b j => if j=0 then 1%n else if j%2=0 then recur (b*b%n) (j/2)
        else b*recur (b*b%n) (j/2)%n) (n.log2+1) 2 n) != 2%n else decide (1<d ∧ d<n ∧ n%d=0)) = true := by decide +kernel
  let j : Fin 256 := ⟨k-1281,by omega⟩
  have eq : 1281+j.val=k := by dsimp [j]; omega
  have result := excluded (table j.val) (prefixed (1281+j.val) 503) (cert j)
  rwa [eq] at result

set_option maxHeartbeats 0 in
private theorem reject_1537 {k : ℕ} (lo : 1537≤k) (hi : k<1793) : ¬(prefixed k 503).Prime := by
  let table := fun j : ℕ => Nat.land (Nat.shiftRight 0x3400070000c000b0000000030003400070000c000b0004400030003400070000c000b11d7400030003400070000c000b0aae400030003400070000c000b0007c00030003400070000c000b0000000030003400070000c000b0000000030003400070000c000b0000000030003400070000c000b010fc00030003400070000c000b0004400030003400070000c000b004e400030003400070000c000b0d3fc00030003400070000c000b0000000030003400070000c000b3660400030003400070000c000b0007c00030003400070000c000b004dc00030003400070000c000b0000000030003400070000c000b0004400030003400070000c000b3731c00030003400070000c000b0007c00030003400070000c000b0000000030003400070000c000b323e400030003400070000c000b0000000030003400070000c000b0007400030003400070000c000b0007c00030003400070000c000b0004400030003400070000c000b01aec00030003400070000c000b1fa6c00030003400070000c000b0059c00030003400070000c000b0007c00030003400070000c000b0057400030003400070000c000b008cc00030003400070000c000b0077c00030003400070000c000b0004400030003400070000c000b0007c00030003400070000c000b0000000030003400070000c000b1096c00030003400070000c000b0007400030003400070000c000b0043400030003400070000c000b0007c00030003400070000c000b0000000030003400070000c000b0004400030003400070000c000b (18*j)) 262143
  have cert : ∀ j : Fin 256, let d := table j.val
    let n := prefixed (1537+j.val) 503
    (if d=0 then (Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun b j => b^j%n)
      (fun _ recur b j => if j=0 then 1%n else if j%2=0 then recur (b*b%n) (j/2)
        else b*recur (b*b%n) (j/2)%n) (n.log2+1) 2 n) != 2%n else decide (1<d ∧ d<n ∧ n%d=0)) = true := by decide +kernel
  let j : Fin 256 := ⟨k-1537,by omega⟩
  have eq : 1537+j.val=k := by dsimp [j]; omega
  have result := excluded (table j.val) (prefixed (1537+j.val) 503) (cert j)
  rwa [eq] at result

set_option maxHeartbeats 0 in
private theorem reject_1793 {k : ℕ} (lo : 1793≤k) (hi : k<2049) : ¬(prefixed k 503).Prime := by
  let table := fun j : ℕ => Nat.land (Nat.shiftRight 0xc000b0000000030003400070000c000b0031c00030003400070000c000b0007c00030003400070000c000b0000000030003400070000c000b0004400030003400070000c000b0144400030003400070000c000b239a400030003400070000c000b0007c00030003400070000c000b000ec00030003400070000c000b0000000030003400070000c000b0007400030003400070000c000b0000000030003400070000c000b0004400030003400070000c000b0000000030003400070000c000b013ac00030003400070000c000b0057400030003400070000c000b0000000030003400070000c000b0007c00030003400070000c000b0000000030003400070000c000b0230c00030003400070000c000b0004400030003400070000c000b2c38400030003400070000c000b0007c00030003400070000c000b038d400030003400070000c000b0007400030003400070000c000b0000000030003400070000c000b0000000030003400070000c000b0007c00030003400070000c000b0004400030003400070000c000b0000000030003400070000c000b0000000030003400070000c000b0000000030003400070000c000b0007c00030003400070000c000b06cec00030003400070000c000b0031c00030003400070000c000b0072400030003400070000c000b0004400030003400070000c000b0007c00030003400070000c000b0007400030003400070000c000b0000000030003400070000c000b0466c00030003400070000c000b0000000030003400070000c000b0007c0003 (18*j)) 262143
  have cert : ∀ j : Fin 256, let d := table j.val
    let n := prefixed (1793+j.val) 503
    (if d=0 then (Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun b j => b^j%n)
      (fun _ recur b j => if j=0 then 1%n else if j%2=0 then recur (b*b%n) (j/2)
        else b*recur (b*b%n) (j/2)%n) (n.log2+1) 2 n) != 2%n else decide (1<d ∧ d<n ∧ n%d=0)) = true := by decide +kernel
  let j : Fin 256 := ⟨k-1793,by omega⟩
  have eq : 1793+j.val=k := by dsimp [j]; omega
  have result := excluded (table j.val) (prefixed (1793+j.val) 503) (cert j)
  rwa [eq] at result


theorem checked_exclusions : H1 := by
  refine ⟨formula,?_⟩
  intro k pos prime
  refine ⟨?_,residues prime⟩
  by_contra left
  by_cases b1 : k<257
  · exact reject_1 (by omega) b1 prime
  by_cases b257 : k<513
  · exact reject_257 (by omega) b257 prime
  by_cases b513 : k<769
  · exact reject_513 (by omega) b513 prime
  by_cases b769 : k<1025
  · exact reject_769 (by omega) b769 prime
  by_cases b1025 : k<1281
  · exact reject_1025 (by omega) b1025 prime
  by_cases b1281 : k<1537
  · exact reject_1281 (by omega) b1281 prime
  by_cases b1537 : k<1793
  · exact reject_1537 (by omega) b1537 prime
  by_cases b1793 : k<2049
  · exact reject_1793 (by omega) b1793 prime
  omega

private theorem cube (t : ℕ) : (20*100^t)^3=8000*10^(6*t) := by
  calc
    (20*100^t)^3 = 20^3 * ((10^2)^t)^3 := by rw [mul_pow]; norm_num
    _ = 8000 * 10^(2*(t*3)) := by rw [←pow_mul,←pow_mul]; rfl
    _ = _ := by rw [show 2*(t*3)=6*t by omega]

theorem progression_of_prefix (original : OMA.R_oeis_a113890_R1_H1_R1.H2) : H2 := by
  obtain ⟨k,pos,prime⟩ := original
  obtain ⟨big,allowed⟩ := checked_exclusions.2 k pos prime
  have divides : ∀ r ∈ ([0,12,18,30,36,42,48,60,66,72,78,90,96,108,120,126,132,138,156,162,168,180,186,192,210,216,222,228] : List ℕ), 6∣r := by decide +kernel
  have full : 6∣k := by
    rw [←Nat.mod_add_div k 240]
    exact Nat.dvd_add (divides _ allowed) (dvd_mul_of_dvd_left (by decide : 6∣240) _)
  obtain ⟨t,rfl⟩ := full
  exact ⟨t,prefixed (6*t) 503,big,allowed,prime,(formula _).trans (cube t).symm⟩

theorem main : H1 → H2 → OMA.R_oeis_a113890_R1_H1_R1.H2 := by
  intro facts progress
  obtain ⟨t,p,big,_,prime,eq⟩ := progress
  have pref := facts.1 (6*t)
  rw [cube] at eq
  have same : prefixed (6*t) 503=p := by omega
  exact ⟨6*t,by omega,same.symm ▸ prime⟩

end OMA.R_oeis_a113890_R1_H1_R1_H2_R1
