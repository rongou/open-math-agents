import OMAReductions.R_oeis_a373616_R2

/-!
A practical base covers positive multiples of itself up to its product with
one plus its divisor sum. Congruence classes of polygonal shifts turn these
multiples into a finite cover. Each bit records a class or an explicit witness.
-/

namespace OMA.PracticalCover

open OMA.S_oeis_a373616 OMA.R_oeis_a373616_R2 ArithmeticFunction

private abbrev Factors := List (ℕ × ℕ)

private def value (fs : Factors) : ℕ := (fs.map fun (p, e) => p ^ e).prod

private def divisorSum (fs : Factors) : ℕ :=
  (fs.map fun (p, e) => ∑ j ∈ Finset.range (e + 1), p ^ j).prod

/-- Factors are processed from the end of the list, from the smallest prime upward. -/
private def validFactors : Factors → Bool
  | [] => true
  | (p, _) :: rest =>
    validFactors rest && decide (p.Prime ∧ (value rest).Coprime p ∧ p ≤ divisorSum rest + 1)

private theorem factors_sound (fs : Factors) (hv : validFactors fs = true) :
    IsPractical (value fs) ∧ sigma 1 (value fs) = divisorSum fs := by
  induction fs with
  | nil => exact ⟨practical_one, by simp [value, divisorSum]⟩
  | cons pe rest ih =>
    rcases pe with ⟨p, e⟩
    simp only [validFactors, Bool.and_eq_true, decide_eq_true_eq] at hv
    obtain ⟨hf, hp, hc, hb⟩ := hv
    obtain ⟨hpr, hsum⟩ := ih hf
    have hmul : IsPractical (value rest * p ^ e) := by
      apply practical_mul_smooth hpr (pow_pos hp.pos _)
      intro q hq hqd
      have he := (Nat.dvd_prime hp).mp (hq.dvd_of_dvd_pow hqd)
      have hqp := he.resolve_left hq.ne_one
      rw [hqp, ← sigma_one_apply, hsum]
      exact hb
    constructor
    · simpa [value, mul_comm] using hmul
    · change sigma 1 (p ^ e * value rest) =
        (∑ j ∈ Finset.range (e + 1), p ^ j) * divisorSum rest
      rw [isMultiplicative_sigma.map_mul_of_coprime ((hc.pow_right e).symm), hsum,
        sigma_apply_prime_pow hp]
      simp

private def polygon (k : ℕ) : ℕ := k * (11 * k - 9) / 2

private def shiftedResidue (lower b k : ℕ) : ℕ := (polygon k + (b - lower % b)) % b

private theorem fold_bits {α : Type} (f : α → ℕ) (ls : List α) (m i : ℕ)
    (h : (ls.foldl (fun u x => u ||| f x) m).testBit i = true) :
    m.testBit i = true ∨ ∃ x ∈ ls, (f x).testBit i = true := by
  induction ls generalizing m with
  | nil => exact Or.inl h
  | cons a ls ih =>
    change (ls.foldl (fun u x => u ||| f x) (m ||| f a)).testBit i = true at h
    rcases ih (m ||| f a) h with ho | ⟨x, hx, hxbit⟩
    · rw [Nat.testBit_or, Bool.or_eq_true] at ho
      exact ho.imp id (fun ha => ⟨a, List.mem_cons_self, ha⟩)
    · exact Or.inr ⟨x, List.mem_cons_of_mem a hx, hxbit⟩

private theorem fold_nonempty_bit {α : Type} (f : α → ℕ) (ls : List α) (i : ℕ)
    (h : (ls.foldl (fun u x => u ||| f x) 0).testBit i = true) :
    ∃ x ∈ ls, (f x).testBit i = true :=
  (fold_bits f ls 0 i h).resolve_left (by simp)

/-- Double the length of a repeated residue mask with one shift and one union. -/
private def tile (b mask : ℕ) : ℕ → ℕ
  | 0 => mask
  | n + 1 =>
    let previous := tile b mask n
    previous ||| (previous <<< (b * 2 ^ n))

private theorem tile_sound {b mask n i : ℕ} (h : (tile b mask n).testBit i = true) :
    ∃ j : ℕ, mask.testBit j = true ∧ i ≡ j [MOD b] := by
  induction n generalizing i with
  | zero => exact ⟨i, h, Nat.ModEq.refl i⟩
  | succ n ih =>
    simp only [tile, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with h | ⟨hle, h⟩
    · exact ih h
    · obtain ⟨j, hj, heq⟩ := ih h
      refine ⟨j, hj, ?_⟩
      calc
        i ≡ i - b * 2 ^ n + b * 2 ^ n [MOD b] := by rw [Nat.sub_add_cancel hle]
        _ ≡ i - b * 2 ^ n + 0 [MOD b] := (dvd_mul_right b (2 ^ n)).modEq_zero_nat.add_left _
        _ ≡ j [MOD b] := by simpa only [Nat.add_zero] using heq

private inductive Moves where
  | all
  | list (values : List ℕ)
  | bits (positions : ℕ)

private def Moves.expand (moves : Moves) (count : ℕ) : List ℕ :=
  match moves with
  | .all => List.range count
  | .list values => values
  | .bits positions => (List.range count).filter positions.testBit

private structure Base where
  factors : Factors
  moves : Moves
  cache : Option ℕ

private structure Exception where
  n : ℕ
  k : ℕ
  factors : Factors

private def seedMask (lower count : ℕ) (base : Base) : ℕ :=
  let b := value base.factors
  let ks := base.moves.expand count
  ks.foldl (fun m k =>
    m ||| (if polygon k < lower then 2 ^ shiftedResidue lower b k else 0)) 0

private def validCache (lower count : ℕ) (base : Base) : Bool :=
  match base.cache with
  | none => true
  | some mask => decide (mask = seedMask lower count base)

private def rowMask (lower count : ℕ) (base : Base) : ℕ :=
  match base.cache with
  | none => seedMask lower count base
  | some mask => mask

private theorem cache_sound {lower count : ℕ} {base : Base} (h : validCache lower count base = true) :
    rowMask lower count base = seedMask lower count base := by
  cases hcache : base.cache with
  | none => simp only [rowMask, hcache]
  | some mask =>
    simp only [validCache, hcache, decide_eq_true_eq] at h
    simpa only [rowMask, hcache] using h

/-- Rotate a residue mask by the offset of a chunk. -/
private def rotate (b mask offset : ℕ) : ℕ :=
  let r := offset % b
  (mask >>> r) ||| ((mask % 2 ^ r) <<< (b - r))

private theorem rotate_sound {b mask offset i : ℕ} (hb : 0 < b)
    (h : (rotate b mask offset).testBit i = true) :
    ∃ j : ℕ, mask.testBit j = true ∧ offset + i ≡ j [MOD b] := by
  let r := offset % b
  have hr : r < b := Nat.mod_lt _ hb
  have ho : offset ≡ r [MOD b] := (Nat.mod_modEq offset b).symm
  simp only [rotate, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_shiftRight,
    Nat.testBit_mod_two_pow, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with hs | ⟨hle, _, hs⟩
  · exact ⟨r + i, hs, ho.add_right i⟩
  · let j := i - (b - r)
    refine ⟨j, hs, ?_⟩
    have he : r + i = j + b := by dsimp [j]; omega
    apply (ho.add_right i).trans
    rw [he]
    exact Nat.add_modEq_right

private def baseMask (lower offset width count : ℕ) (base : Base) : ℕ :=
  let b := value base.factors
  tile b (rotate b (rowMask lower count base) offset) ((width / b).log2 + 1)

private def validBase (lower upper count : ℕ) (base : Base) : Bool :=
  validFactors base.factors &&
    decide (upper ≤ value base.factors * (divisorSum base.factors + 1)) &&
    validCache lower count base

private def Represents (n : ℕ) : Prop := ∃ p k : ℕ, IsPractical p ∧ n = p + polygon k

private theorem congruence_sound {upper n k : ℕ} {fs : Factors}
    (hsmall : polygon k < n) (hupper : n ≤ upper) (hvalid : validFactors fs = true)
    (hcap : upper ≤ value fs * (divisorSum fs + 1))
    (hmod : n ≡ polygon k [MOD value fs]) : Represents n := by
  obtain ⟨hpr, hsum⟩ := factors_sound fs hvalid
  obtain ⟨q, hq⟩ := (Nat.modEq_iff_dvd' hsmall.le).mp hmod.symm
  have hq0 : 0 < q := by
    by_contra! hz
    simp [show q = 0 by omega] at hq
    omega
  have hle : value fs * q ≤ value fs * (divisorSum fs + 1) := by omega
  refine ⟨value fs * q, k, practical_mul hpr hq0 ?_, by omega⟩
  rw [← sigma_one_apply, hsum]
  exact le_of_mul_le_mul_left hle hpr.1

private theorem base_sound {lower upper offset width count x : ℕ} {base : Base}
    (hbound : lower + (offset + x) ≤ upper) (hv : validBase lower upper count base = true)
    (h : (baseMask lower offset width count base).testBit x = true) : Represents (lower + (offset + x)) := by
  let b := value base.factors
  simp only [validBase, Bool.and_eq_true, decide_eq_true_eq] at hv
  obtain ⟨⟨hvalid, hcap⟩, hmask⟩ := hv
  have hb : 0 < b := (factors_sound base.factors hvalid).1.1
  obtain ⟨i, hi, hmod⟩ := tile_sound h
  obtain ⟨j, hj, hr⟩ := rotate_sound hb hi
  rw [cache_sound hmask] at hj
  obtain ⟨k, _, hk⟩ := fold_nonempty_bit _ _ j hj
  by_cases hsmall : polygon k < lower
  · rw [if_pos hsmall, Nat.testBit_two_pow, decide_eq_true_eq] at hk
    have hx : offset + x ≡ polygon k + (b - lower % b) [MOD b] :=
      ((hmod.add_left offset).trans hr).trans (hk ▸ (Nat.mod_modEq _ _))
    have he : lower % b + (b - lower % b) = b :=
      Nat.add_sub_of_le (Nat.mod_lt lower hb).le
    have ha : lower + (b - lower % b) ≡ b [MOD b] :=
      ((Nat.mod_modEq lower b).symm.add_right _).trans
        (by rw [he])
    have hn : lower + (offset + x) ≡ polygon k [MOD b] := by
      calc
        lower + (offset + x) ≡ lower + (polygon k + (b - lower % b)) [MOD b] := hx.add_left lower
        _ = polygon k + (lower + (b - lower % b)) := by ac_rfl
        _ ≡ polygon k + b [MOD b] := ha.add_left _
        _ ≡ polygon k [MOD b] := Nat.add_modEq_right
    exact congruence_sound (by omega) hbound hvalid hcap hn
  · simp [hsmall] at hk

private def validException (lower : ℕ) (e : Exception) : Bool :=
  validFactors e.factors && decide (lower ≤ e.n ∧ e.n = value e.factors + polygon e.k)

private abbrev SparseBlock := ℕ × List ℕ

/- Each entry packs a local bit index, a base index and a polygonal index. -/
private def witnessBit (entry : ℕ) : ℕ := entry / 1048576
private def witnessBase (entry : ℕ) : ℕ := entry / 4096 % 256
private def witnessMove (entry : ℕ) : ℕ := entry % 4096

private def witnessValid (lower start : ℕ) (bases : List Base) (w : ℕ) : Bool :=
  match bases[witnessBase w]? with
  | none => false
  | some b => decide (polygon (witnessMove w) < lower ∧
      lower + (start + witnessBit w) ≡ polygon (witnessMove w) [MOD value b.factors])

private def sparseValid (lower offset : ℕ) (bases : List Base) (block : SparseBlock) : Bool :=
  block.2.all (witnessValid lower (offset + block.1) bases)

private def sparseMask (blocks : List SparseBlock) : ℕ :=
  blocks.foldl (fun m block => m |||
    ((block.2.foldl (fun q w => q ||| 2 ^ witnessBit w) 0) <<< block.1)) 0

private theorem sparse_sound {lower upper offset count i : ℕ}
    {bases : List Base} {blocks : List SparseBlock}
    (hrows : bases.all (validBase lower upper count) = true)
    (hblocks : blocks.all (sparseValid lower offset bases) = true)
    (hupper : lower + (offset + i) ≤ upper)
    (h : (sparseMask blocks).testBit i = true) : Represents (lower + (offset + i)) := by
  obtain ⟨block, hmem, hbit⟩ := fold_nonempty_bit _ _ i h
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at hbit
  obtain ⟨hpos, hm⟩ := hbit
  obtain ⟨w, hwmem, hwbit⟩ := fold_nonempty_bit _ _ (i - block.1) hm
  rw [Nat.testBit_two_pow, decide_eq_true_eq] at hwbit
  have hvblock : block.2.all (witnessValid lower (offset + block.1) bases) = true :=
    List.all_eq_true.mp hblocks block hmem
  have hw := List.all_eq_true.mp hvblock w hwmem
  cases hf : bases[witnessBase w]? with
  | none => simp [witnessValid, hf] at hw
  | some b =>
    simp only [witnessValid, hf, decide_eq_true_eq] at hw
    have hb := List.all_eq_true.mp hrows b (List.mem_of_getElem? hf)
    simp only [validBase, Bool.and_eq_true, decide_eq_true_eq] at hb
    obtain ⟨⟨hvalid, hcap⟩, _⟩ := hb
    have heq : offset + block.1 + witnessBit w = offset + i := by omega
    rw [heq] at hw
    exact congruence_sound (by have := hw.1; omega) hupper hvalid hcap hw.2

private def blockMask (lower offset width count : ℕ) (bases : List Base)
    (sparse : List SparseBlock) (extras : List Exception) : ℕ :=
  ((bases.foldl (fun m base => m ||| baseMask lower offset width count base) 0) |||
    sparseMask sparse) |||
    (extras.foldl (fun m e => m |||
      (if lower + offset ≤ e.n then 2 ^ (e.n - (lower + offset)) else 0)) 0)

private def Covered (lower offset width count : ℕ) (bases : List Base)
    (sparse : List SparseBlock) (extras : List Exception) : Prop :=
  blockMask lower offset width count bases sparse extras % 2 ^ width = 2 ^ width - 1

private theorem block_sound {lower upper count offset width : ℕ} {bases otherBases : List Base}
    {sparse : List SparseBlock} {extras : List Exception}
    (hrows : bases.all (validBase lower upper count) = true)
    (hother : otherBases.all (validBase lower upper count) = true)
    (hsparse : sparse.all (sparseValid lower offset otherBases) = true)
    (hextras : extras.all (validException lower) = true)
    (hc : Covered lower offset width count bases sparse extras) (n : ℕ)
    (hlo : lower + offset ≤ n) (hhi : n < lower + offset + width) (hupper : n ≤ upper) :
    Represents n := by
  let i := n - (lower + offset)
  have hi : i < width := by dsimp [i]; omega
  have hni : lower + (offset + i) = n := by dsimp [i]; omega
  have hmask : blockMask lower offset width count bases sparse extras % 2 ^ width = 2 ^ width - 1 := hc
  have hb := congrArg (fun m : ℕ => m.testBit i) hmask
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_two_pow_sub_one, hi, decide_true,
    Bool.true_and, blockMask, Nat.testBit_or, Bool.or_eq_true] at hb
  rcases hb with (hbase | hsparseBit) | hextra
  · obtain ⟨base, hmem, hbit⟩ := fold_nonempty_bit _ _ i hbase
    rw [← hni]
    exact base_sound (by omega : lower + (offset + i) ≤ upper)
      (List.all_eq_true.mp hrows base hmem) hbit
  · rw [← hni]
    exact sparse_sound hother hsparse (by omega : lower + (offset + i) ≤ upper) hsparseBit
  · obtain ⟨e, he, heq⟩ := fold_nonempty_bit _ _ i hextra
    by_cases hstart : lower + offset ≤ e.n
    · rw [if_pos hstart, Nat.testBit_two_pow, decide_eq_true_eq] at heq
      have hv := List.all_eq_true.mp hextras e he
      simp only [validException, Bool.and_eq_true, decide_eq_true_eq] at hv
      obtain ⟨hvalid, _, heqsum⟩ := hv
      have hn : n = e.n := by dsimp [i] at heq; omega
      exact ⟨value e.factors, e.k, (factors_sound e.factors hvalid).1, hn.trans heqsum⟩
    · simp [hstart] at heq


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def range1Dense1 : List Base :=
  [⟨[(2, 10)], .all,
     none⟩,
   ⟨[(31, 1), (2, 5)], .all,
     none⟩,
   ⟨[(17, 1), (2, 6)], .all,
     none⟩,
   ⟨[(37, 1), (2, 5)], .all,
     none⟩,
   ⟨[(13, 1), (11, 1), (2, 3)], .all,
     none⟩,
   ⟨[(5, 3), (2, 3)], .all,
     none⟩,
   ⟨[(19, 1), (3, 1), (2, 4)], .all,
     none⟩,
   ⟨[(11, 1), (7, 1), (3, 1), (2, 2)], .all,
     none⟩,
   ⟨[(41, 1), (2, 5)], .bits 0x231b1f4621391fcfe4331d4ba0339c47c7f1594ae5f3d967e3f379acb5e3dbc5a6fbfbf8f7e3da78e6bbf1bf14ebaef6fdfb75eabdb9fcc2c1affd7f,
     none⟩,
   ⟨[(19, 1), (7, 1), (2, 3)], .all,
     none⟩,
   ⟨[(3, 3), (2, 5)], .all,
     none⟩,
   ⟨[(11, 1), (2, 7)], .bits 0x4200a090498313a11411af540c601e8a12484899e12f45637924a5156c690a49f14f011c0ea014c41369ca03acf0ce28ca5c64395d0d449040d6d2083e0fab4b507c00,
     none⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem range1Dense1_valid : range1Dense1.all (validBase 1612173 2000000 542) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def range1Dense2 : List Base :=
  [⟨[(43, 1), (2, 5)], .bits 0x3401b0800703f13a0a0610a113c110400ee4f9d92c8764f303c7e9da184020ba99d74c630000000000000000000000000000000038a6fd379923e07358f6b358ab6c2d21,
     none⟩,
   ⟨[(19, 1), (2, 6)], .all,
     none⟩,
   ⟨[(23, 1), (2, 6)], .bits 0x20440200084400410c100040104004400a0601928084a9184b4404808c4728a080481c00388220300a486ac8160028646605c82094a4b460001708c43422111228700290,
     none⟩,
   ⟨[(43, 1), (7, 1), (2, 2)], .bits 0x2040c00624042020408c00000c4040404880000cc040c400044c4880c0c4990548499155d4819b750b5ba464019b760cd38e66edeedf7b7229e28cd3f46b14c593b825be,
     none⟩,
   ⟨[(29, 1), (5, 1), (2, 3)], .bits 0x201020210810100021080011042508009184210800b0a4210910908421089a12a42008829084288802b684a0180210843999d391852198d3d08e359bc2b0c43b0a431285,
     none⟩,
   ⟨[(11, 1), (3, 1), (2, 5)], .bits 0x1040249248001349248009249040209249301249049009009040201241001209249001241248249261341243148209048049249249240009049208201249249049209249,
     none⟩,
   ⟨[(13, 2), (2, 3)], .bits 0x20201c242400100484040e040a0004048410221002040000102c10bc021414b205018006072c25000602283e0a13281c0b05043e4040020a131d2204010a32a8ae25872,
     none⟩,
   ⟨[(11, 1), (5, 2), (2, 2)], .bits 0x10040100101143501412202431465134036306704500361246540517021251045512bbc0ecf5d6faf820f75e5dd1cbb71faed98dbd8719cd91d515affdd6b67fdfda52f8,
     none⟩,
   ⟨[(11, 1), (7, 1), (2, 4)], .bits 0x1140882021000000180580e406011c20a021040d502442c83000064135008d842029204c284961e00c00a10805020c211880b0492b406c2ca4009702f08a0b3901494025,
     none⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem range1Dense2_valid : range1Dense2.all (validBase 1612173 2000000 542) = true := by
  decide +kernel

private def range1Dense : List Base := range1Dense1 ++ range1Dense2

private theorem range1Dense_valid : range1Dense.all (validBase 1612173 2000000 542) = true := by
  simp [range1Dense, range1Dense1_valid, range1Dense2_valid]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def range1Tail1 : List Base :=
  [⟨[(7, 1), (5, 1), (3, 1), (2, 3)], .all, none⟩,
   ⟨[(37, 1), (3, 1), (2, 3)], .all, none⟩,
   ⟨[(5, 2), (3, 2), (2, 2)], .all, none⟩,
   ⟨[(31, 1), (5, 1), (3, 1), (2, 1)], .all, none⟩,
   ⟨[(13, 1), (3, 2), (2, 3)], .all, none⟩,
   ⟨[(17, 1), (7, 1), (2, 3)], .all, none⟩,
   ⟨[(5, 1), (3, 1), (2, 6)], .all, none⟩,
   ⟨[(23, 1), (7, 1), (3, 1), (2, 1)], .all, none⟩,
   ⟨[(3, 5), (2, 2)], .all, none⟩,
   ⟨[(7, 2), (5, 1), (2, 2)], .all, none⟩,
   ⟨[(41, 1), (3, 1), (2, 3)], .all, none⟩,
   ⟨[(11, 1), (5, 1), (3, 2), (2, 1)], .all, none⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem range1Tail1_valid : range1Tail1.all (validBase 1612173 2000000 542) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def range1Tail2 : List Base :=
  [⟨[(7, 1), (3, 2), (2, 4)], .all, none⟩,
   ⟨[(13, 2), (3, 1), (2, 1)], .all, none⟩,
   ⟨[(17, 1), (5, 1), (3, 1), (2, 2)], .all, none⟩,
   ⟨[(43, 1), (3, 1), (2, 3)], .all, none⟩,
   ⟨[(37, 1), (7, 1), (2, 2)], .all, none⟩,
   ⟨[(13, 1), (5, 1), (2, 4)], .all, none⟩,
   ⟨[(29, 1), (3, 2), (2, 2)], .all, none⟩,
   ⟨[(13, 1), (7, 1), (3, 1), (2, 2)], .all, none⟩,
   ⟨[(23, 1), (3, 1), (2, 4)], .all, none⟩,
   ⟨[(31, 1), (3, 2), (2, 2)], .all, none⟩,
   ⟨[(7, 1), (5, 1), (2, 5)], .all, none⟩,
   ⟨[(17, 1), (11, 1), (3, 1), (2, 1)], .all, none⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem range1Tail2_valid : range1Tail2.all (validBase 1612173 2000000 542) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def range1Tail3 : List Base :=
  [⟨[(47, 1), (3, 1), (2, 3)], .all, none⟩,
   ⟨[(41, 1), (7, 1), (2, 2)], .all, none⟩,
   ⟨[(3, 2), (2, 7)], .all, none⟩,
   ⟨[(7, 2), (3, 1), (2, 3)], .all, none⟩,
   ⟨[(5, 2), (3, 1), (2, 4)], .all, none⟩,
   ⟨[(31, 1), (5, 1), (2, 3)], .all, none⟩,
   ⟨[(13, 1), (3, 1), (2, 5)], .all, none⟩,
   ⟨[(19, 1), (11, 1), (3, 1), (2, 1)], .all, none⟩,
   ⟨[(53, 1), (3, 1), (2, 3)], .all, none⟩,
   ⟨[(5, 1), (2, 8)], .all, none⟩,
   ⟨[(23, 1), (7, 1), (2, 3)], .all, none⟩,
   ⟨[(43, 1), (5, 1), (3, 1), (2, 1)], .all, none⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem range1Tail3_valid : range1Tail3.all (validBase 1612173 2000000 542) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def range1Tail4 : List Base :=
  [⟨[(13, 1), (5, 2), (2, 2)], .all, none⟩,
   ⟨[(47, 1), (7, 1), (2, 2)], .all, none⟩,
   ⟨[(7, 1), (3, 1), (2, 6)], .all, none⟩,
   ⟨[(17, 1), (5, 1), (2, 4)], .all, none⟩,
   ⟨[(7, 3), (2, 2)], .all, none⟩,
   ⟨[(29, 1), (3, 1), (2, 4)], .all, none⟩,
   ⟨[(59, 1), (3, 1), (2, 3)], .all, none⟩,
   ⟨[(11, 2), (3, 1), (2, 2)], .all, none⟩,
   ⟨[(37, 1), (5, 1), (2, 3)], .all, none⟩,
   ⟨[(53, 1), (7, 1), (2, 2)], .all, none⟩,
   ⟨[(31, 1), (3, 1), (2, 4)], .all, none⟩,
   ⟨[(17, 1), (11, 1), (2, 3)], .all, none⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem range1Tail4_valid : range1Tail4.all (validBase 1612173 2000000 542) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def range1Tail5 : List Base :=
  [⟨[(47, 1), (2, 5)], .all, none⟩,
   ⟨[(19, 1), (5, 1), (2, 4)], .all, none⟩,
   ⟨[(7, 2), (2, 5)], .all, none⟩,
   ⟨[(29, 1), (7, 1), (2, 3)], .all, none⟩,
   ⟨[(41, 1), (5, 1), (2, 3)], .all, none⟩,
   ⟨[(13, 1), (2, 7)], .all, none⟩,
   ⟨[(19, 1), (11, 1), (2, 3)], .all, none⟩,
   ⟨[(53, 1), (2, 5)], .all, none⟩,
   ⟨[(43, 1), (5, 1), (2, 3)], .all, none⟩,
   ⟨[(11, 1), (5, 1), (2, 5)], .all, none⟩,
   ⟨[(23, 1), (5, 1), (2, 4)], .all, none⟩,
   ⟨[(29, 1), (2, 6)], .all, none⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem range1Tail5_valid : range1Tail5.all (validBase 1612173 2000000 542) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def range1Tail6 : List Base :=
  [⟨[(59, 1), (2, 5)], .all, none⟩,
   ⟨[(11, 2), (2, 4)], .all, none⟩,
   ⟨[(61, 1), (2, 5)], .all, none⟩,
   ⟨[(23, 1), (11, 1), (2, 3)], .all, none⟩,
   ⟨[(71, 1), (5, 1), (3, 1), (2, 1)], .all, none⟩,
   ⟨[(11, 2), (5, 1), (2, 2)], .all, none⟩,
   ⟨[(61, 1), (5, 1), (2, 3)], .all, none⟩,
   ⟨[(29, 1), (11, 1), (2, 3)], .all, none⟩,
   ⟨[(31, 1), (11, 1), (2, 3)], .all, none⟩,
   ⟨[(67, 1), (3, 1), (2, 4)], .all, none⟩,
   ⟨[(37, 1), (11, 1), (2, 3)], .all, none⟩,
   ⟨[(41, 1), (11, 1), (2, 3)], .all, none⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem range1Tail6_valid : range1Tail6.all (validBase 1612173 2000000 542) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def range1Tail7 : List Base :=
  [⟨[(47, 1), (11, 1), (2, 3)], .all, none⟩,
   ⟨[(67, 1), (2, 6)], .all, none⟩,
   ⟨[(79, 1), (2, 6)], .all, none⟩,
   ⟨[(19, 1), (17, 1), (2, 4)], .all, none⟩,
   ⟨[(83, 1), (2, 6)], .all, none⟩,
   ⟨[(67, 1), (11, 1), (2, 3)], .all, none⟩,
   ⟨[(71, 1), (11, 1), (2, 3)], .all, none⟩,
   ⟨[(101, 1), (11, 1), (3, 1), (2, 1)], .all, none⟩,
   ⟨[(107, 1), (2, 6)], .all, none⟩,
   ⟨[(79, 1), (11, 1), (2, 3)], .all, none⟩,
   ⟨[(97, 1), (11, 1), (2, 3)], .all, none⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem range1Tail7_valid : range1Tail7.all (validBase 1612173 2000000 542) = true := by
  decide +kernel

private def range1Tail : List Base := range1Tail1 ++ range1Tail2 ++ range1Tail3 ++ range1Tail4 ++ range1Tail5 ++ range1Tail6 ++ range1Tail7

private theorem range1Tail_valid : range1Tail.all (validBase 1612173 2000000 542) = true := by
  simp [range1Tail, range1Tail1_valid, range1Tail2_valid, range1Tail3_valid, range1Tail4_valid, range1Tail5_valid, range1Tail6_valid, range1Tail7_valid]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def range1Sparse1 : List SparseBlock :=
  [(0, [31498774, 194007252, 329494861, 990052569, 1144193056, 1766871372, 1834013059, 2171642355, 2374127737, 2411761986, 2491457986, 2578669851, 3484455363, 3669008859, 3896705050, 4676718954, 5039460565, 5274358278, 5362520526, 5557522874, 5579665847, 5755879719, 5797638279, 5897331033, 5915021716, 6479253955, 7083151723, 7147135465, 7312986310, 7562399953, 8043708536, 8657072242, 9242271765, 9244348754, 10534322246, 10869600597, 11336220723, 11833250284, 11921477655, 12204478880, 12243202453, 12762329595, 13431455780, 13758431479, 13989183503, 14085611588, 14941224999, 16866525276, 17159036938]),
   (16384, [838922585, 1112563919, 1149374601, 1492193619, 2031153191, 2044756101, 2302697594, 2508480546, 2793415137, 2847953281, 2930831387, 2973798697, 3146969588, 3562209487, 3898642902, 4059107560, 4351611253, 4457501088, 4635758748, 4870828284, 4917960781, 5562761519, 6454026651, 7948255409, 8384532977, 8506081353, 8696037484, 9130103059, 9215959343, 9460318693, 9867194545, 10105323820, 10604257759, 11240755682, 11341435217, 11372892502, 11628789949, 11995955682, 12238000600, 12443492427, 12483489879, 12725653746, 12909044024, 13128368329, 13219418504, 13439619492, 13779456527, 14722039858, 14968643995, 14990512370, 15195980001, 15484518579, 15793656021, 16069652732, 16212058319, 16614768844]),
   (32768, [265293932, 787579048, 1214353734, 1277362589, 1526788345, 1554108573, 1695617396, 1820360937, 2429555087, 2711720342, 2728530062, 2779791851, 2935001507, 2948600129, 3571470582, 3674247442, 4029968752, 4250104303, 4468023695, 4888580373, 5246030336, 5466288159, 5569085512, 5616234625, 6525349912, 6701511016, 6724591764, 7384154142, 7421874317, 8056312336, 8418033921, 8631996473, 8704368652, 9037767120, 9292615942, 9828364444, 9874591956, 10305720458, 10393555241, 10885272047, 11202163056, 11563798850, 12112163176, 12155228297, 12318810513, 12449775807, 13014098320, 13334811036, 13489016962, 13555011891, 13587452342, 13891637769, 14137954784, 14173626655, 14426374501, 15074525193, 15577747969, 15923777613, 16648245695, 16773239146, 17043689542]),
   (49152, [59842764, 234983481, 562155801, 591438202, 599851297, 609259871, 698376333, 889327833, 1894851075, 1912606834, 1931538477, 2476769821, 2771411136, 2930807259, 3006464320, 3427860999, 3687858556, 3981660428, 4378857961, 4463849511, 4610785436, 5729423769, 5891035198, 5941379333, 6315692344, 6886052104, 6951076319, 7243600089, 7652737086, 7924130191, 8574398804, 8726278165, 8826057031, 8986317246, 9407963201, 9766662557, 9861005610, 10005848405, 10220511499, 10362081577, 10505785707, 10734277071, 10962030934, 11400179961, 11402441006, 11528237342, 11591151797, 11835383992, 12041908554, 12204515400, 12449878023, 12629246154, 12786438469, 13303337044, 13523538136, 14199943285, 14425280812, 14504005978, 14740054263, 15161602160, 15312515344, 15476158947, 15586230434, 16224735319, 16743797058]),
   (65536, [99668355, 145887339, 941642110, 1486921902, 1923207645, 1958744289, 2107654605, 2237796694, 2253525199, 2480201871, 2687603152, 2725286280, 2902479145, 3061993761, 3222515828, 3830489484, 4022362346, 4062220485, 4535152703, 5226221570, 5707596256, 5767234010, 5877334463, 6289613077, 6855815374, 7859179904, 8702382448, 9124708613, 10055885157, 10205855831, 10249970024, 10987061254, 11047030808, 11067941035, 11330052303, 11354223089, 11670683733, 11953799226, 12046106738, 12386889743, 12491718687, 12577894539, 12923720175, 13162877415, 13364166927, 14673002772, 14968525227, 15528497399, 15954087960, 16250835390, 16588771402, 16602145236, 16651604489, 17106493517, 17158922417]),
   (81920, [444751986, 486543506, 805327321, 1101124046, 1237319962, 1315979795, 2029129800, 2217775571, 2353070425, 2407535129, 2652922078, 2789236833, 3187712018, 3215130862, 3633385879, 5118316903, 5485162563, 5546082348, 5668823094, 5703430184, 5897232898, 5903515845, 6021996595, 6321926268, 6716264620, 6990028893, 7471141236, 7628611835, 7839379649, 8361365894, 8531406937, 8766120178, 10119827824, 10261586141, 10287608216, 10602225856, 10712293817, 10804560122, 10916786251, 11129827734, 11387670705, 11582812342, 12605173871, 12907118796, 12943639033, 13353750760, 14118223954, 14218727681, 14350832006, 14373933557, 14391795964, 14637175160, 14909735139, 15609168294, 15706685912, 15949930571, 15987638536, 17172619588]),
   (98304, [263327856, 546504740, 678625624, 838963602, 892404235, 1129369732, 1192235524, 1258295785, 2024935531, 2364678232, 2427785627, 2626736380, 2631991749, 2836591063, 3272630439, 3456225497, 4265615825, 4503736816, 4783800573, 4871885302, 5951742129, 6196072924, 6671237453, 7225741627, 7498457395, 8709509462, 8839500229, 8986317118, 9124860125, 9559908559, 9590313477, 9596785026, 9878651119, 9904984246, 10465042922, 11177837073, 11221864837, 11424489779, 11497697631, 11565986085, 11595157966, 11622486474, 11651780770, 11839537595, 12446818469, 12674179603, 12736024989, 13349617840, 13369348453, 13390455261, 13555003416, 13610680657, 13732176114, 14187294909, 14905540624, 14994854417, 15331299775, 15340830757, 15463543296, 15482245452, 15536791735, 15970066869, 16227963002, 16358858919, 16835981549, 16997458414]),
   (114688, [273682620, 1036190097, 1146339471, 1369604261, 1460687239, 1569743095, 2068934983, 2386563345, 2504016362, 3587281359, 3804549265, 3811643835, 3820146795, 3852480641, 4772102251, 4867649693, 5207293982, 5665460640, 5712683202, 6195007921, 6422528348, 6502261028, 6629335517, 6865097056, 7206879735, 7441760676, 7705088122, 7708323960, 7730221178, 7988277726, 8400207923, 8453710086, 8554385774, 9071292512, 9078604021, 9303032202, 9875509453, 10071584831, 10446979376, 10578096281, 10864300263, 10871640425, 11151610208, 11583754392, 11954835844, 12707701195, 13016015055, 13705998451, 13805613125, 13959774343, 14115999941, 14178881733, 14321467614, 14531186990, 14607716736, 14619336726, 14843683089, 15191834690, 15459402179, 16522449188, 16940814705]),
   (131072, [143659540, 465670513, 518000741, 951119920, 956498210, 1142120468, 1262489969, 2007077254, 2231390674, 2425393444, 2570097056, 2582663688, 2702201031, 2917155062, 3859898804, 3910336596, 4218556483, 4350738735, 5250531656, 5546143972, 5782045101, 6021116133, 6031450514, 6263279628, 6395506811, 6559002643, 6678446327, 7373807705, 7452426779, 8280633767, 8606781657, 8878465168, 9026404394, 9585123596, 10105221372, 10211070429, 10419716612, 10483667141, 10573844849, 11065626932, 11243028510, 11598336428, 11866787951, 13520478453, 13791011154, 13819478400, 14077223271, 14221971568, 14333047039, 14377050355, 14514409869, 14772457529, 14891897149, 15014752328, 16664031514, 17093951742]),
   (147456, [143745060, 265322615, 387068351, 461439353, 700612906, 790650942, 1210094085, 1801519566, 2548093045, 2773549335, 3031629840, 3783283122, 3811594592, 3827405133, 4152443081, 4377956800, 4723855895, 4849889300, 5363507707, 5436908052, 5442126325, 5541970447, 5741085179, 5821763970, 5875237400, 5923451087, 5938282536, 5950865680, 6200234356, 6231769208, 6273647016, 6306271349, 6316622226, 6369120718, 7260401754, 8071979374, 8729399452, 8749351130, 8839524550, 9657516077, 9662730688, 9816805677, 9901896128, 10024612329, 10244829613, 10326442193, 10978816389, 11329966615, 11550167104, 11752501314, 11994664984, 12074369515, 12287295638, 12440343010, 12604080314, 12916420710, 13147087213, 13551796506, 13611565455, 14080307314, 14127558932, 14302679442, 14328873095, 15008309620, 15235826109, 15608119615, 15746503127, 16240410802, 16263467170, 16291725735, 16869556226, 17037324585]),
   (163840, [598933643, 713044130, 948158514, 1391595784, 1489014921, 1645232532, 2049143134, 2675110104, 3895529819, 4051726346, 4319117400, 4515414397, 4859129901, 5116142040, 5148532838, 5191520723, 5208301592, 5603786882, 5754622233, 6214086981, 6437273659, 6751801603, 7622160415, 7774339158, 7789936855, 8085819752, 9249685615, 9352323355, 9577721937, 9605026249, 9941791204, 11136946588, 11373101574, 11467366882, 12209893665, 12408889806, 12571398636, 12798005340, 13029638254, 13494255676, 13496324147, 13516189933, 13583270366, 14123311263, 14396002631, 14433841340, 14842753296, 14953763116, 15459274968, 15813579060, 16692478280, 16862216639]),
   (180224, [299896997, 542118140, 912412886, 1145290977, 1982025950, 2539655285, 2643481047, 2831221210, 3703623977, 3774976497, 4154499470, 4168343907, 4542627889, 5407572351, 5612196338, 5842706714, 5926572490, 5945671734, 6055833779, 6604988579, 6619685143, 6676345171, 6705648155, 6749688319, 6785425635, 7148273700, 7251124640, 7277146274, 7512035674, 7765758422, 8441078189, 8458965072, 8535449738, 8570053052, 8975864090, 9198129665, 9254867021, 9723466084, 9862074751, 10026545230, 10223857765, 10766787090, 10931544596, 11221901846, 11487166624, 11503964507, 11576345033, 11725230098, 11998048574, 12457185786, 12536832522, 12716109827, 13070602743, 13181673739, 13872857109, 13948178950, 14407631370, 15143739534, 15216955737, 16279339215, 16306430184]),
   (196608, [197283946, 214966463, 884003203, 961704268, 1249927410, 1257377971, 1404051971, 1612775918, 1727062208, 1736483074, 1889669357, 2040725998, 2336423994, 2575368601, 3075719436, 3166769393, 3761439003, 4142985363, 4211102057, 4378857865, 4407218404, 5765296174, 5812359624, 6303056219, 6623989852, 7401140238, 7872774370, 8272285940, 8316453104, 8323678334, 8486191572, 8583864637, 8621510933, 8646774934, 8989544903, 9030562017, 9215971743, 9322955107, 9524379664, 9804222870, 9807352324, 9936372146, 10005577909, 10026508590, 10481570266, 10546717165, 10634694918, 10976498001, 11034460416, 11399266680, 11598327856, 11694965159, 11736764587, 11823845897, 12017762431, 12736106886, 12846170587, 13482594814, 13611638892, 13648486553, 14551208428, 14906577410, 15641612799, 15737221538, 15793688758, 16092766235, 16161767511, 16311681122]),
   (212992, [752914669, 932381047, 1067716670, 1121149052, 1760621000, 1776328965, 1941983665, 2546078033, 3385872604, 3779289569, 3934286022, 4291891612, 4324348289, 5653942553, 5845881176, 6117433662, 6587187462, 6824267953, 7071613241, 7201657154, 7289721273, 7301239083, 7449100434, 7580196879, 8249339984, 8579703077, 8601538827, 8843882637, 9064083697, 9339707904, 9695158325, 9922900483, 11218907408, 11412705770, 12110045343, 12297900194, 12440309922, 12862885920, 12886114471, 13560201633, 13722779899, 13738688725, 13980799023, 14179037309, 14223081962, 14925435390, 15003062729, 15150895367, 15662584244, 15762235506, 16047509850, 16758362406, 16947311070]),
   (229376, [317911272, 393380131, 449974364, 938537032, 997265827, 1026580672, 1077969018, 1085517904, 1132687570, 1346461978, 1620115956, 2107834734, 2443198781, 2850226438, 2861568500, 3017843222, 3296858249, 3517977056, 3727884827, 5043757134, 5351936489, 5583770100, 6018847146, 7851803145, 8358236464, 8469352748, 8476692881, 8842743839, 9295765751, 9336623473, 9431126238, 9515892843, 10192298002, 10589569531, 10664214702, 10940879310, 11186311538, 11246227660, 11768361112, 12567376071, 12759269746, 13493137825, 14297530779, 14600413706, 15036682769, 15272648943, 15721341319, 15921582194, 16289689987, 16345428449, 16550764754, 16602136599, 16906195259, 17037508946, 17169453413]),
   (245760, [235020386, 697340356, 1326608596, 1399050309, 1856057605, 1965224237, 2035290367, 2380427686, 2712670240, 3251655055, 3267428626, 3292741674, 3293651007, 3390136756, 3429965952, 3690012672, 5022749014, 5057319283, 6033535081, 6101942459, 6284136836, 6405767407, 6850466060, 7029899737, 7789888012, 8099303738, 8115155019, 8240955451, 8473694556, 8665690434, 8814370918, 8911868299, 9055744234, 9782391124, 10402927012, 10864361671, 10940923934, 11136967183, 11300512268, 11449504152, 11590980021, 11999969674, 12009431356, 12263121203, 12320903350, 12409045166, 12972130363, 13526630682, 13783552471, 13966238040, 15430848801, 15603957831, 15646077351, 15863947540, 16054972936, 16174514388, 16263438678]),
   (262144, [277975431, 440434858, 686920019, 1304432922, 1312838065, 1649545295, 2122342601, 2310148400, 2826109464, 2967536094, 3559919952, 3703591249, 4353692025, 4776460523, 4870738364, 4965110208, 5321564187, 5481132368, 6066033127, 6229749772, 6648213921, 7230173235, 7315976279, 8346861714, 8369738181, 8989450495, 9067175987, 9680474537, 9872638088, 10564424011, 10813112841, 10827628693, 10894725430, 11439968694, 11932991994, 12401574283, 12669137342, 12955382235, 12967936328, 13644136761, 14218695161, 14534508908, 15021989910, 15054631151, 15856607358, 16715350508, 16953512265]),
   (278528, [496050300, 509886806, 1488019920, 1686175921, 1806790827, 1828741465, 2281705865, 2381558056, 2665504870, 2755854874, 3380633769, 3510771745, 3524305412, 3652436080, 4055933297, 4558180619, 5112897962, 6046155118, 6407950344, 6612423181, 7380099509, 7856984479, 8002769098, 8680165409, 9022996828, 9220374980, 9789571074, 9985605776, 10151415900, 10377826756, 10403025412, 10730181140, 10824516048, 11000631515, 11190427810, 11369713691, 11425538082, 11737874861, 11886690473, 12295606469, 12365877719, 12423569801, 12778050037, 13523619847, 13973344629, 14272364624, 14661206342, 14696907009, 14901534784, 15463350624, 16128250191, 16188109013, 16663146880, 17176797196]),
   (294912, [417452149, 464609392, 522211806, 674251072, 766546411, 1409348034, 1754402903, 2032181614, 2068975948, 2279821638, 2408599764, 2676158633, 2745393629, 3207811328, 3252711433, 3637551564, 3729805615, 3814756869, 4242608454, 4360003701, 4547866708, 5189595535, 5544907194, 5622481437, 6057689239, 6162612527, 6825378012, 7295996389, 7517381044, 7630733660, 7794225604, 8078270962, 8175788431, 8408572171, 9056555548, 9373524395, 9659679082, 10451218712, 10483683846, 10924101989, 11001692233, 11421286730, 12051308751, 12396523862, 12702511197, 13013881312, 13871907311, 15516897702, 15788470407, 16082014708, 16366211609, 16401920246, 16502489550, 16581263855, 16852730242]),
   (311296, [476143813, 576737653, 1081106531, 1891668210, 1893744966, 2011410805, 2253525199, 2561912939, 2600644809, 2624770344, 3055685854, 3162542209, 3225489697, 3481313394, 3745538234, 3783303417, 3785380222, 3862978657, 3905032394, 3987739008, 4015177980, 4134732184, 4308602988, 4932518345, 5020614841, 5163385002, 5282746886, 5782962459, 5940437255, 7076016337, 7135662604, 7720731152, 7848595983, 8074203265, 8129794295, 8218767465, 8661434394, 8687473132, 9315570138, 9922839056, 10263523754, 10653855837, 11168403920, 11707404420, 12084842748, 12515004755, 12728754448, 12848394655, 13210026310, 13351710988, 13530894738, 13845467393, 13846450332, 14066729059, 14386659369, 15424774310, 15718195686, 16172261491, 16187920869, 16277148035, 16334758365, 16487944369, 16572907796, 16812069396]),
   (327680, [1000362174, 1363230753, 1582322159, 1610838521, 2290155697, 2596315514, 2705347041, 2746241472, 3095531785, 3485663249, 4200624206, 4240740682, 4268818683, 4277146115, 4336996537, 4655714426, 4995437082, 5284892889, 5577617880, 5599514906, 5809135713, 6135390352, 6229651663, 6264209813, 7225962603, 7574978954, 8101351553, 8216838161, 8336249094, 8437064117, 9239249323, 9352351755, 9548374094, 9658486799, 9677312300, 9773879364, 10484908360, 10682962186, 11365756931, 11450540489, 11507314694, 11842621733, 11862577660, 11910815987, 12106891805, 12257853757, 12463440350, 12814680092, 13053739204, 13446967669, 14272364880, 14432739665, 14602666486, 15105925206, 15213965612, 15764390302, 15863972340, 16440664163, 16515109286, 16634761345, 16640938341, 16991166554]),
   (344064, [37810257, 902000874, 1044435085, 1160814907, 1415619094, 1988141362, 2259742763, 2292408589, 2301727200, 2736824605, 3151167676, 3235975590, 3701665821, 4002419220, 4192276774, 4535316716, 4808966573, 5250281784, 5332013164, 5381534193, 5505044989, 5806129396, 5982228807, 6621761659, 7032996219, 7080124745, 7499444290, 9342816694, 9867296989, 10084397159, 10099986802, 10328477725, 10446106782, 10597962112, 10601164965, 10685091869, 10952597628, 11025838107, 11053199647, 11446346010, 12320833830, 12333605118, 12918559146, 13057917423, 13148164624, 13506842836, 13617008782, 13911462256, 14231277706, 14664528071, 15049216042, 15542059374, 15644774633, 16394551800, 16455327903, 16546623590, 16641974504, 16714305937, 16803676548, 17140142302]),
   (360448, [1015062825, 1549799925, 1942081713, 2671792650, 2706624719, 4438626740, 4993454382, 5186298285, 5450539494, 5494542777, 5676163548, 6685741506, 8321745145, 8467255803, 9026367746, 9194086409, 9265414369, 9826210107, 11898212811, 11975819335, 12264198585, 12288299403, 12307271927, 12370186287, 12402618785, 12423753801, 12470735055, 12511744042, 12769755262, 12970922230, 13056037147, 13091483996, 13229081097, 13312782434, 13500428819, 13686018330, 13691392327, 13779562671, 14384370069, 14400143663, 14515630208, 14934872139, 14953783311, 15333347699, 15957250398, 16594866717, 16893800952]),
   (376832, [447746432, 475124124, 484692085, 675315938, 764633252, 1031864386, 1088487510, 1097961944, 1121009820, 1466044438, 1806737483, 1989189956, 3425894432, 3803381776, 3904901498, 4731240890, 5020807617, 5108879369, 5140328597, 5205164121, 5209444729, 5304750539, 5402325346, 5528133977, 5764120612, 6791692815, 6945869833, 7005573596, 7040336366, 7384088798, 7436726394, 7730106842, 7934615555, 9410019862, 9880850744, 10132410739, 10138702204, 10217546041, 10472321536, 10731131390])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem range1Sparse1_valid :
    range1Sparse1.all (sparseValid 1612173 0 range1Tail) = true := by
  decide +kernel

private def range1Extra1 : List Exception := [⟨1843802, 543, [(29, 1), (11, 2), (2, 6)]⟩]

private theorem range1Extra1_valid : range1Extra1.all (validException 1612173) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem range1Covered1 :
    Covered 1612173 0 387828 542 range1Dense range1Sparse1 range1Extra1 := by
  unfold Covered
  decide +kernel

private theorem range1Represents (n : ℕ) (hlo : 1612173 ≤ n) (hhi : n ≤ 2000000) : Represents n := by
  exact block_sound range1Dense_valid range1Tail_valid
      range1Sparse1_valid range1Extra1_valid range1Covered1 n (by omega) (by omega) hhi

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def range2Dense1 : List Base :=
  [⟨[(11, 1), (3, 1), (2, 5)], .all,
     none⟩,
   ⟨[(11, 1), (2, 7)], .all,
     none⟩,
   ⟨[(11, 1), (7, 1), (2, 4)], .all,
     none⟩,
   ⟨[(23, 1), (2, 6)], .all,
     none⟩,
   ⟨[(47, 1), (2, 5)], .all,
     none⟩,
   ⟨[(13, 2), (2, 3)], .all,
     none⟩,
   ⟨[(41, 1), (2, 5)], .all,
     none⟩,
   ⟨[(17, 1), (11, 1), (2, 3)], .all,
     none⟩,
   ⟨[(43, 1), (2, 5)], .all,
     none⟩,
   ⟨[(29, 1), (5, 1), (2, 3)], .all,
     none⟩,
   ⟨[(19, 1), (2, 6)], .all,
     none⟩,
   ⟨[(53, 1), (2, 5)], .bits 0x21cc189025c0cbbc27d843360794b330274cb190e58d37bea789729a25a5b58aeeb155b78d9dd5bdc220deb1efadb7514ded2175a2ac2ff58ffd8ff8ac2dff7fa57726ffecef5faffdfffd1,
     none⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem range2Dense1_valid : range2Dense1.all (validBase 2000001 3000000 604) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def range2Dense2 : List Base :=
  [⟨[(31, 1), (5, 1), (2, 3)], .all,
     none⟩,
   ⟨[(3, 2), (2, 7)], .all,
     none⟩,
   ⟨[(19, 1), (11, 1), (2, 3)], .bits 0x50b0988330e2426af96393e050ea8a72f068eac8d09b03f8f05b6ae0639181822a93d9e339e040f393e2f2329a13ca4bbbc817f71bf7aa1efd0fdbaf13c46fdb892d67fdcff5bd7bef787b8,
     none⟩,
   ⟨[(7, 3), (2, 2)], .all,
     none⟩,
   ⟨[(59, 1), (2, 5)], .bits 0x2904731d0806130d004e6e4f01c229b3314a2070000442a028ca001320d4410402d008431841043252d8e800515660d241618894490c8c0c19020719404e6c3b72ca2880106011c241c8212,
     none⟩,
   ⟨[(5, 1), (2, 8)], .all,
     none⟩,
   ⟨[(29, 1), (2, 6)], .bits 0x80c5486092c081212268db4014e01149829c922ce514836e0980d215b6b491ca100e4f7065e612efee385117281ea2184ae41fb5059a797802e88607ef46eab327f17169d3f4275060587dc,
     none⟩,
   ⟨[(13, 1), (2, 7)], .bits 0x497261521a30609306ac610aba5d784d826479a090a471730f0d1d4baf4668da138a3cd6e0b9b1596f437f683e5998bd705a5e7ffe9f6caf0ad10d895102d881e748cfeca7d06e90b5fed53,
     none⟩,
   ⟨[(61, 1), (2, 5)], .bits 0x81820002020600000080008204138492282004044014010c2c20a4a4228c0180ac0000220001005aa00c84e80009651428400009411001608200a0ca0020005081040c84052201205550,
     none⟩,
   ⟨[(11, 2), (2, 4)], .bits 0xaa0220491d03215100092d180054030c90428400804023308809251d9d0280850ae2020288151819b10400228e051029021200009220271010262c0090e0c01a909942240708818ea82c104,
     none⟩,
   ⟨[(53, 1), (3, 1), (2, 3)], .bits 0x80480480480480480494480490480490490490490490490490090490092490092490092490092490092490092c9009249049249049249049249a4924924d241249241249249249249249249,
     none⟩,
   ⟨[(31, 1), (2, 6)], .bits 0x5000000080000042380401020020042002200009d0080014a1002140403c1202200aa08408000000000600881001006040000104800088884010088460012004c010101,
     none⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem range2Dense2_valid : range2Dense2.all (validBase 2000001 3000000 604) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def range2Dense3 : List Base :=
  [⟨[(17, 1), (5, 1), (2, 4)], .all,
     none⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem range2Dense3_valid : range2Dense3.all (validBase 2000001 3000000 604) = true := by
  decide +kernel

private def range2Dense : List Base := range2Dense1 ++ range2Dense2 ++ range2Dense3

private theorem range2Dense_valid : range2Dense.all (validBase 2000001 3000000 604) = true := by
  simp [range2Dense, range2Dense1_valid, range2Dense2_valid, range2Dense3_valid]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def range2Tail1 : List Base :=
  [⟨[(7, 1), (3, 2), (2, 4)], .all, none⟩,
   ⟨[(17, 1), (5, 1), (3, 1), (2, 2)], .all, none⟩,
   ⟨[(7, 1), (5, 2), (3, 1), (2, 1)], .all, none⟩,
   ⟨[(5, 1), (3, 3), (2, 3)], .all, none⟩,
   ⟨[(13, 1), (7, 1), (3, 1), (2, 2)], .all, none⟩,
   ⟨[(23, 1), (3, 1), (2, 4)], .all, none⟩,
   ⟨[(37, 1), (5, 1), (3, 1), (2, 1)], .all, none⟩,
   ⟨[(31, 1), (3, 2), (2, 2)], .all, none⟩,
   ⟨[(7, 1), (5, 1), (2, 5)], .all, none⟩,
   ⟨[(47, 1), (3, 1), (2, 3)], .all, none⟩,
   ⟨[(19, 1), (5, 1), (3, 1), (2, 2)], .all, none⟩,
   ⟨[(7, 2), (3, 1), (2, 3)], .all, none⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem range2Tail1_valid : range2Tail1.all (validBase 2000001 3000000 604) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def range2Tail2 : List Base :=
  [⟨[(11, 1), (3, 3), (2, 2)], .all, none⟩,
   ⟨[(5, 2), (3, 1), (2, 4)], .all, none⟩,
   ⟨[(29, 1), (7, 1), (3, 1), (2, 1)], .all, none⟩,
   ⟨[(17, 1), (3, 2), (2, 3)], .all, none⟩,
   ⟨[(41, 1), (5, 1), (3, 1), (2, 1)], .all, none⟩,
   ⟨[(13, 1), (3, 1), (2, 5)], .all, none⟩,
   ⟨[(19, 1), (11, 1), (3, 1), (2, 1)], .all, none⟩,
   ⟨[(23, 1), (7, 1), (2, 3)], .all, none⟩,
   ⟨[(43, 1), (5, 1), (3, 1), (2, 1)], .all, none⟩,
   ⟨[(3, 4), (2, 4)], .all, none⟩,
   ⟨[(13, 1), (5, 2), (2, 2)], .all, none⟩,
   ⟨[(31, 1), (7, 1), (3, 1), (2, 1)], .all, none⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem range2Tail2_valid : range2Tail2.all (validBase 2000001 3000000 604) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def range2Tail3 : List Base :=
  [⟨[(47, 1), (7, 1), (2, 2)], .all, none⟩,
   ⟨[(11, 1), (5, 1), (3, 1), (2, 3)], .all, none⟩,
   ⟨[(7, 1), (3, 1), (2, 6)], .all, none⟩,
   ⟨[(29, 1), (3, 1), (2, 4)], .all, none⟩,
   ⟨[(7, 1), (5, 2), (2, 3)], .all, none⟩,
   ⟨[(59, 1), (3, 1), (2, 3)], .all, none⟩,
   ⟨[(17, 1), (7, 1), (3, 1), (2, 2)], .all, none⟩,
   ⟨[(11, 2), (3, 1), (2, 2)], .all, none⟩,
   ⟨[(13, 1), (7, 1), (2, 4)], .all, none⟩,
   ⟨[(61, 1), (3, 1), (2, 3)], .all, none⟩,
   ⟨[(37, 1), (5, 1), (2, 3)], .all, none⟩,
   ⟨[(53, 1), (7, 1), (2, 2)], .all, none⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem range2Tail3_valid : range2Tail3.all (validBase 2000001 3000000 604) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def range2Tail4 : List Base :=
  [⟨[(31, 1), (3, 1), (2, 4)], .all, none⟩,
   ⟨[(23, 1), (11, 1), (3, 1), (2, 1)], .all, none⟩,
   ⟨[(19, 1), (5, 1), (2, 4)], .all, none⟩,
   ⟨[(3, 1), (2, 9)], .all, none⟩,
   ⟨[(11, 1), (7, 1), (5, 1), (2, 2)], .all, none⟩,
   ⟨[(7, 2), (2, 5)], .all, none⟩,
   ⟨[(5, 2), (2, 6)], .all, none⟩,
   ⟨[(29, 1), (7, 1), (2, 3)], .all, none⟩,
   ⟨[(41, 1), (5, 1), (2, 3)], .all, none⟩,
   ⟨[(43, 1), (5, 1), (2, 3)], .all, none⟩,
   ⟨[(31, 1), (7, 1), (2, 3)], .all, none⟩,
   ⟨[(11, 1), (5, 1), (2, 5)], .all, none⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem range2Tail4_valid : range2Tail4.all (validBase 2000001 3000000 604) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def range2Tail5 : List Base :=
  [⟨[(17, 1), (13, 1), (2, 3)], .all, none⟩,
   ⟨[(37, 1), (3, 1), (2, 4)], .all, none⟩,
   ⟨[(7, 1), (2, 8)], .all, none⟩,
   ⟨[(23, 1), (5, 1), (2, 4)], .all, none⟩,
   ⟨[(47, 1), (5, 1), (2, 3)], .all, none⟩,
   ⟨[(17, 1), (7, 1), (2, 4)], .all, none⟩,
   ⟨[(41, 1), (3, 1), (2, 4)], .all, none⟩,
   ⟨[(19, 1), (13, 1), (2, 3)], .all, none⟩,
   ⟨[(5, 3), (2, 4)], .all, none⟩,
   ⟨[(23, 1), (11, 1), (2, 3)], .all, none⟩,
   ⟨[(2, 11)], .all, none⟩,
   ⟨[(37, 1), (7, 1), (2, 3)], .all, none⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem range2Tail5_valid : range2Tail5.all (validBase 2000001 3000000 604) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def range2Tail6 : List Base :=
  [⟨[(13, 1), (5, 1), (2, 5)], .all, none⟩,
   ⟨[(19, 1), (7, 1), (2, 4)], .all, none⟩,
   ⟨[(17, 1), (2, 7)], .all, none⟩,
   ⟨[(13, 1), (11, 1), (2, 4)], .all, none⟩,
   ⟨[(37, 1), (2, 6)], .all, none⟩,
   ⟨[(11, 2), (5, 1), (2, 2)], .all, none⟩,
   ⟨[(29, 1), (11, 1), (2, 3)], .all, none⟩,
   ⟨[(31, 1), (11, 1), (2, 3)], .all, none⟩,
   ⟨[(29, 1), (13, 1), (2, 3)], .all, none⟩,
   ⟨[(37, 1), (11, 1), (2, 3)], .all, none⟩,
   ⟨[(11, 2), (7, 1), (2, 2)], .all, none⟩,
   ⟨[(41, 1), (11, 1), (2, 3)], .all, none⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem range2Tail6_valid : range2Tail6.all (validBase 2000001 3000000 604) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def range2Tail7 : List Base :=
  [⟨[(67, 1), (7, 1), (2, 3)], .all, none⟩,
   ⟨[(43, 1), (11, 1), (2, 3)], .all, none⟩,
   ⟨[(37, 1), (13, 1), (2, 3)], .all, none⟩,
   ⟨[(47, 1), (11, 1), (2, 3)], .all, none⟩,
   ⟨[(67, 1), (2, 6)], .all, none⟩,
   ⟨[(71, 1), (2, 6)], .all, none⟩,
   ⟨[(17, 2), (2, 4)], .all, none⟩,
   ⟨[(53, 1), (11, 1), (2, 3)], .all, none⟩,
   ⟨[(73, 1), (2, 6)], .all, none⟩,
   ⟨[(73, 1), (11, 1), (3, 1), (2, 1)], .all, none⟩,
   ⟨[(79, 1), (2, 6)], .all, none⟩,
   ⟨[(19, 1), (17, 1), (2, 4)], .all, none⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem range2Tail7_valid : range2Tail7.all (validBase 2000001 3000000 604) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def range2Tail8 : List Base :=
  [⟨[(59, 1), (11, 1), (2, 3)], .all, none⟩,
   ⟨[(83, 1), (2, 6)], .all, none⟩,
   ⟨[(67, 1), (11, 1), (2, 3)], .all, none⟩,
   ⟨[(97, 1), (2, 6)], .all, none⟩,
   ⟨[(101, 1), (2, 6)], .all, none⟩,
   ⟨[(103, 1), (2, 6)], .all, none⟩,
   ⟨[(79, 1), (11, 1), (2, 3)], .all, none⟩,
   ⟨[(101, 1), (11, 1), (2, 3)], .all, none⟩,
   ⟨[(107, 1), (11, 1), (2, 3)], .all, none⟩,
   ⟨[(127, 1), (11, 1), (2, 3)], .all, none⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem range2Tail8_valid : range2Tail8.all (validBase 2000001 3000000 604) = true := by
  decide +kernel

private def range2Tail : List Base := range2Tail1 ++ range2Tail2 ++ range2Tail3 ++ range2Tail4 ++ range2Tail5 ++ range2Tail6 ++ range2Tail7 ++ range2Tail8

private theorem range2Tail_valid : range2Tail.all (validBase 2000001 3000000 604) = true := by
  simp [range2Tail, range2Tail1_valid, range2Tail2_valid, range2Tail3_valid, range2Tail4_valid, range2Tail5_valid, range2Tail6_valid, range2Tail7_valid, range2Tail8_valid]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def range2Sparse1 : List SparseBlock :=
  [(0, [1836310736, 2792436064, 3201556660, 3419542023, 3471933712, 4274233410, 4368605422, 4585521708, 5123518477, 5280899282, 5535523200, 5796672009, 6123839674, 6819094960, 8266186856, 8313209322, 8678252594, 9131098586, 9524359427, 10021450020, 12759093809, 13061120114, 13286830368, 15702516280, 16655671570]),
   (16384, [2426642758, 2940317906, 4075933723, 4716675509, 4919947850, 4927484088, 5035307173, 6215020784, 6698442834, 7085506724, 9145868502, 9907138897, 9942671489, 10702959120, 10898915589, 11687567573, 12367003846, 13093667035]),
   (32768, [513823206, 962949357, 978420127, 1132712337, 1691353428, 3070308746, 3255996620, 4051882346, 5426618640, 5429723285, 5517791678, 6118519331, 7962210463, 8619532386, 9484689860, 10160779749, 11527041420, 13819322520, 14086725749, 14423470296]),
   (49152, [842121512, 1752228059, 1757610297, 1802572112, 2103681614, 2895155727, 3335569967, 3729875268, 3957375006, 4312834084, 4932518122, 4982022619, 5214724327, 6793998651, 6897565957, 6919651603, 7256383594, 9011749237, 9411108891, 11671720307, 11727352097, 12510581171, 13447082202, 13543456898, 13567644056, 14974763172, 15287378104, 15441408590, 15837823041]),
   (65536, [13803764, 681611750, 1012035767, 1562399269, 2590216397, 3282141718, 3288490401, 4058018277, 6245511570, 6863151407, 7168090694, 7221653744, 7696617538, 10121089250, 11232391441, 11486191877, 11520942099, 12198105487, 13015003362, 15954153568, 16827720154]),
   (81920, [1563689048, 2058424488, 3057725778, 3432067564, 4794122777, 4929487060, 5001863446, 5578445361, 6103855344, 6184579494, 6307324160, 8257675267, 8805032148, 9003217094, 9333563527, 9544294622, 9550561362, 11211546706, 11435881030, 11718930609, 11797639747, 12477014031, 12856767012, 14036508677, 14571180241, 15871316346]),
   (98304, [600043586, 1109426533, 3606053376, 3783418033, 3972038978, 4286611633, 5132812667, 6508638376, 7202844708, 8335274311, 9090343143, 9121800584, 10641142162, 10810908902, 13415751989, 13953544376, 14079308035, 14602494465, 15281090932, 15338610745, 15601840315, 16309649886, 17027985819]),
   (114688, [2458001450, 2498834763, 4370563361, 4513092058, 5154005144, 5455978595, 6893428958, 7145029949, 8108683636, 8318591380, 9294602642, 9587204180, 13902098822, 14260871233, 15445561573, 16062108205]),
   (131072, [342974864, 1642303678, 1959866676, 2479890504, 3469975815, 5260743247, 5498810665, 5956981295, 6219366803, 6706925682, 8666619916, 8949789099, 8974958619, 11058409886, 11491660123, 13089513555, 13803651522, 14146576792, 16710435002]),
   (147456, [807641366, 2312228951, 2647892199, 2814411298, 3759214604, 4070617301, 4196438325, 7326519683, 9058820352, 9285378640, 10968309986, 11025797432, 12903797285, 13755310549, 14089810007, 14319362165, 14607851672, 14916247724]),
   (163840, [117604649, 363061286, 904053293, 904966240, 992317494, 1133744316, 1329664114, 2077397588, 4370801105, 4405305791, 4590923829, 4600136067, 5490475282, 6088294749, 6184538533, 6397489212, 6790599010, 7142027512, 7179690571, 8494719044, 8655085678, 8664621552, 8914063444, 9087004885, 9963708638, 10397876706, 10688204908, 12508635551, 12986646639, 13349442067, 13612769582, 14192500847]),
   (180224, [412283452, 1063621006, 3420590542, 3920732232, 5533598183, 5549383961, 6080835608, 6232752242, 6436250197, 7362105575, 8308985865, 9174139303, 10245775576, 10541367543, 10893787460, 11431674165, 11604853000, 12831502772, 13564518961, 14907842748, 15575675030, 15647924731, 15810621517, 16424915265, 16508879249, 17119084877]),
   (196608, [157360473, 760316039, 1373777925, 1531019609, 3298959494, 3390341135, 3701772581, 4066611566, 4686279063, 5461110874, 6095569079, 7036121629, 7586636163, 7731347847, 8215867656, 8451785122, 9467707444, 9610228084, 10037141650, 11773665506, 11783917934, 12481552635, 12654449122, 12745793896, 14327881770, 15690047651, 16011792846]),
   (212992, [1666224695, 2322752080, 2486436419, 2706633175, 2907734359, 4735447506, 4957716865, 5825917313, 6264496270, 6325031425, 8161206475, 9013735762, 9197138195, 10555044262, 10686075344, 11945533690, 12939620594]),
   (229376, [494035376, 1321349321, 2422288606, 3955364290, 4021415939, 4725969208, 5389828210, 8692813893, 9261166826, 9595523144, 10124161552, 10661048896, 10906394796, 11548139575, 11677032730, 12362944605, 12829356320, 14369718378, 14407757865, 16194347154, 16782635220, 16905523478]),
   (245760, [1059201222, 1726144541, 3459408376, 3582103818, 6020018340, 8410759191, 9648070767, 10729267633, 11037548798, 12528562409, 15687905487, 17159069890]),
   (262144, [133468491, 323031154, 416538740, 1438879945, 2540724311, 3084931582, 3401679321, 3604066439, 4354834644, 4560294407, 4952564264, 5095104911, 5239779508, 5617242484, 7428309474, 8387887360, 9043030241, 10652582331, 10968113161, 14582567320, 15918612823, 16236388514]),
   (278528, [179446344, 409043373, 2127585832, 2721198432, 3218264116, 3489992842, 3872702599, 3888263289, 5924524293, 6587294262, 6640808183, 6826406045, 8084889742, 10039091317, 11309023311, 13253144763, 13961826568, 14764024006, 15404662968]),
   (294912, [36880936, 156336716, 285385249, 622972934, 2496758063, 2528260120, 3144778067, 3823136901, 5519942170, 5775581382, 6436196694, 7316988162, 8885907685, 9619837165, 10261475349, 10386338319, 12122849532, 12492771861, 14189363545, 14856380849, 14963319341, 15985725892, 16587444680, 17014432101]),
   (311296, [70332915, 457372105, 1127317779, 1685098880, 1787965631, 2172678714, 4238540982, 5302669615, 5798859221, 5934997618, 6114271259, 6377517318, 6468821375, 6512886227, 7611634003, 7645200456, 8928887160, 10417672603, 10885423271, 11377176942, 12191928659, 12382806412, 13238350204, 13406064943, 13738586693, 13845488217, 14594220301, 15915442310, 16573805021, 16610664460]),
   (327680, [1422107193, 2183307606, 3587252239, 3614634091, 4977623187, 5791384051, 6135255331, 7031771589, 7280381979, 8400261507, 9000026592, 10901012585, 11089760769, 13136888289, 13938897255, 15574753335, 16348491779, 16647270969, 16873869449]),
   (344064, [313602408, 1601212875, 1675796542, 3950240171, 4896989358, 5048012957, 5205491753, 5787279915, 7495377433, 7507943578, 9607172405, 9839894654, 9848369330, 9927036979, 10359001568, 10490229113, 10864435228, 11071992048, 11919282512, 12330549840, 12796879214, 14011220310, 14375027012, 15143661598, 15494885935, 17162281504]),
   (360448, [891388414, 2395128370, 2929754694, 3307401733, 5560758443, 7028842912, 7940964711, 10260373975, 10810835205, 11028951486, 11967476263, 12234928193, 13210214798, 13631619178, 13988073634, 15320916067, 15393194538, 16299258058, 17013244396]),
   (376832, [195203110, 670118240, 2559644156, 2762137910, 6056702522, 7087403536, 7207932501, 8246047098, 8890982976, 9708876328, 11946426924, 12793872719, 13183918676, 14807146876, 14883557814, 15327089084, 15525351838, 16015987126]),
   (393216, [1742843934, 1758536160, 2815496276, 2984403486, 3318861959, 3493933458, 6118461896, 6183690684, 6514077849, 6952186141, 7932682823, 8769274131, 9641804019, 11672891426, 11880603798, 12048212526, 12965839367, 16164880586, 16263537006, 16268853795]),
   (409600, [1312972882, 2105778250, 3766563098, 4984135695, 5260738972, 5296378216, 6517997873, 6995120155, 7058165907, 7809815050, 7919968292, 7956848809, 9020006982, 9130144131, 10193383548, 10803826747, 10898923889, 12767506561, 14644510806, 14974857519, 15257928267]),
   (425984, [339935641, 877736148, 2088939809, 5335188033, 6143840792, 6272712734, 7858204989, 8122302550, 8422232442, 8583655845, 8894066982, 9081889124, 9132146911, 9397473670, 9812599366, 11562668355, 12291444982, 12451025254, 12922728569, 14420148394, 16115663095, 16705941665, 16783515909, 16848658594]),
   (442368, [330317875, 519172168, 568467582, 2113142976, 2202066974, 2965569641, 3381792876, 3500343317, 4378042715, 5057425739, 6180421774, 6410023116, 7067598978, 7361130658, 9175183558, 9241178471, 9298972978, 11466285200, 12037730481, 12173103471, 12544193011, 14963368397, 15072244254, 15111119408, 15831707990, 16300339260]),
   (458752, [1617985867, 2108977304, 2373066875, 2652930085, 2879586565, 2952917058, 3804373138, 4755317108, 5158002724, 6526410893, 7054843910, 9008451995, 9646149712, 10382029271, 11530379762, 11556475108, 13368316327, 15336616134, 16186056834, 16259354741, 16340099195, 16642183419, 17017340375]),
   (475136, [909246851, 1223987712, 2186486084, 4898091515, 8175890567, 8584925203, 8702157076, 10786955803, 10838106454, 11890950617, 12003099120, 12095529179, 12872491250, 13159702873, 13584437347, 13737550036, 14119149607, 14339313976, 14675128504, 14933930038, 15455101011]),
   (491520, [162619968, 3337687451, 4104282342, 4164071832, 4227862930, 6027362313, 6224581153, 7540437307, 7621128537, 7876923953, 8182075779, 8329072992, 8612188199, 10166137088, 10211070549, 10461786604, 10717569564, 11708436846, 12295856670, 13293973861, 13403037758, 13683007663, 13896953991, 14193652201, 14293238147, 14434828429, 14751404450, 16098886159]),
   (507904, [911339535, 926064792, 1375969345, 1410527756, 1876099447, 2074276117, 2914160648, 3160457693, 5503025378, 6673375458, 7453417609, 8034218045, 8545222823, 8790384827, 9224466455, 9425903700, 9816895845, 10222625344, 10876072393, 12150940050, 12974170164, 13139718632, 15374459341, 15641706644, 16202633810, 16818253928]),
   (524288, [1555108200, 1643122979, 1828749594, 1982046565, 2690728386, 3426767250, 3428921934, 3846205810, 5036487176, 6238134324, 6852514224, 6861906442, 7427317907, 7546679844, 7729226323, 9834730003, 10221646121, 10312782307, 11060633929, 11193708835, 13152522747, 15150059809, 15848341821, 16046436928, 16345436258]),
   (540672, [1176539349, 2365608410, 2620510211, 2704474232, 3330355697, 3479228749, 5189673556, 5750501922, 5878395357, 6051586131, 8074191250, 8599450092, 9705668858, 9735217641, 10207015229, 11425378481, 12142579874, 13677695369, 15036588209, 15152115909, 16419889192]),
   (557056, [1155793310, 1690402866, 3352535591, 3483537638, 5919285500, 6361907224, 6919577711, 7101194697, 7331770482, 7969415649, 8802963688, 8928858627, 8993636908, 9453994161, 10193363391, 10356961492, 10957852933, 11285012853, 14320607647, 14392893677, 15211811011, 15311482917, 15683698727, 16668205218, 17120411723]),
   (573440, [155259378, 221368440, 607158392, 759177246, 1684033998, 2340614321, 4303528401, 6773821794, 9296675254, 10308694256, 12274901238, 12631265805, 12804177992, 13776228742, 14284984459, 14725390792, 14854295758, 16749125860, 16972288453]),
   (589824, [2125774867, 3333611747, 5150634426, 5790368005, 5837762784, 6054654542, 6183620796, 8285884974, 10263634082, 11374141504, 11507191853, 12795928968, 13230973405, 14986285410, 16430158199, 16968175646]),
   (606208, [1976770772, 2978083314, 3961827334, 4600193480, 4870824135, 5356286153, 6129160263, 6217179388, 6299902486, 7318151720, 7767994937, 9542279170, 9639690620, 9693069474, 9891295695, 10483720222, 10819440894, 11018572226, 11671871752, 13122035749, 14066692555, 14211387935, 14491414537, 15962710571, 16948261056]),
   (622592, [140538334, 1267806735, 5789282439, 5920522269, 5978050644, 7131562063, 7477539147, 8282939848, 10778431611, 10809848020, 11627733043, 12536795730, 12828475509, 14037311512, 14971572485, 15100637400, 15481286713]),
   (638976, [4198670482, 5968494818, 6284149116, 6765580489, 7093662068, 8851210287, 8863768951, 8924434984, 9333399699, 9599951427, 9641816595, 9990017344, 10419748967, 10952520228, 12264329578, 12493914163, 12500214332, 16653603173]),
   (655360, [1644204497, 2263110222, 2357387697, 2687705283, 4071719427, 7340122465, 7758586251, 9960595955, 13795320105, 14735814679, 16855998467]),
   (671744, [1409429513, 2083647560, 2211590159, 2258870662, 3227701310, 4445102379, 4810006755, 5490352326, 5923537199, 6267449500, 7255171423, 7905292675, 9478247003, 9808478629, 10259394905, 10797224527, 11316253041, 14325842365, 15097467261, 15213826468, 16013901849]),
   (688128, [291692685, 1125359724, 2411868657, 2616328544, 4151345744, 4970320274, 5214711908, 5985439746, 6029488382, 6190088379, 6234022236, 6714032675, 7130534394, 7188148464, 7464001822, 7803641989, 8407560502, 10748228037, 10774229112, 10783580742, 11002839060, 11270238665, 12907970861, 13962993673, 14027898941]),
   (704512, [596766924, 1189085758, 1567760571, 2237837678, 2637377848, 3286258141, 3307446725, 4068630705, 4232306921, 8957108734, 9011589165, 9957532106, 9988939918, 10243801535, 10831929446, 11643736641, 11794461066, 13129355612, 13647483232, 14450561060, 14801973458, 15387078742, 15910068392, 16563568969, 16704963024]),
   (720896, [956490017, 2885841025, 4655775858, 6159507894, 6317707807, 7817367552, 8292229329, 9557897336, 10234229105, 10362282517, 10780602620, 11261882825, 13096820934, 13395685427, 14310015299, 14755561866, 15859761199, 15980552273, 16358899979, 16656728388, 16955712006, 17066647969]),
   (737280, [1968361844, 2283917333, 2905747792, 3487801406, 3605164509, 5193617756, 5853323421, 7448113728, 7482863850, 7645229459, 7649534395, 8395067597, 8451613258, 8517845256, 8835379685, 10516177220, 11144470610, 11279565047, 15517880899, 15573529138, 16269779310, 16555172089, 16787841157]),
   (753664, [243532305, 260055097, 1090544126, 2328920372, 2471531063, 4065562983, 4591825427, 7141941424, 7324475836, 8060547312, 8063734165, 8265150901, 8780873910, 9071243795, 9161584796, 9388093727, 9423671299, 9832616380, 9989902651, 10640134371, 11237785716, 11410858149, 11625681328, 12555886797, 12838908018, 14996922734, 15211708515, 15547424931, 16406135150, 16683016461]),
   (770048, [818151682, 2058481808, 2983219623, 3145806337, 3269587517, 3623911809, 3951354257, 3958395456, 4784795971, 5078298648, 5819801694, 6914490790, 7459623014, 9031622775, 9267413078, 10308723248, 10522747099, 11476722156, 12771946946, 13133611108, 13451374818, 13715452074, 14706495868, 14797676922, 15019815474, 15564050856, 16779485477]),
   (786432, [2201272611, 2207392316, 2916135284, 3205521423, 3648139336, 4274094657, 4460777565, 4969300467, 5357285508, 5794549805, 6423597374, 6532661390, 8788283540, 10694570448, 10868515068, 11367895135, 11729539333, 12261212228, 12997280056, 13599003167, 13709230149, 13714583696, 15098622304, 15630312021, 15759237444, 16133566998, 16448278733, 16615862686]),
   (802816, [1171427367, 4241752647, 4373701160, 4855083549, 6947021068, 7235174674, 7497449726, 7519371651, 8582856927, 9067274699, 9155297832, 9654325643, 10103128339, 11766104356, 11835355488, 14047842340, 14534451207, 15007265041, 17123484102]),
   (819200, [276980266, 1554145717, 2310083016, 2362617991, 2373079268, 3757068768, 4158980221, 5709652439, 5716021496, 6351409484, 6843134054, 7692398865, 8050987485, 8232726568, 10170331320, 10627326255, 10786873371, 11390824779, 12313501735, 12403638372, 14033190984, 14693871716, 14845849630, 14957969564, 15279952034, 15602983233, 16167080326, 16188047421, 16380059780, 16505909479]),
   (835584, [794853518, 2433778255, 2981240979, 3239129580, 3866251480, 4107350439, 7268859913, 7452324164, 9402700235, 9434054812, 9675481267, 10144194581, 12663828839, 16325550540]),
   (851968, [92471569, 1177850120, 2354197028, 2955125014, 3003146657, 4634976418, 5248266404, 5317419288, 5588947334, 5840605478, 6440509918, 6888149244, 7138976314, 7476384182, 7652634837, 8743264325, 9316618756, 10237325832, 12842996129, 13593772434, 14090863133, 14098141556, 14522851889, 14956921009, 15045013513, 15270695416, 15477030986, 16211222930]),
   (868352, [1941082248, 2114183674, 2186453239, 2715034180, 6471024712, 6518219098, 6591418590, 7795372166, 9667060216, 10406310146, 11765203266, 13040160777, 13687095847, 14693925172, 14738853930, 15198171358, 15420555397, 16059097240, 16084275795, 16939925976]),
   (884736, [311464476, 471994677, 530735221, 597709205, 895623214, 3350274480, 3409092760, 3853590912, 4098924607, 4189139336, 4802674697, 5054280074, 5863653610, 5979124134, 8577429849, 10129371697, 11497705700, 11981120085, 12693082556, 12789739703, 13707014490, 14482022467, 14687474192, 15599784500, 15627084240, 15650054507, 16614830439]),
   (901120, [155332857, 703631963, 2241966101, 3169972368, 3500273694, 4620063245, 5710721229, 5831258220, 6387044947, 6726787163, 9454104578, 11215712650, 11499757595, 11710607873, 12646973743, 15868375095, 16580108345, 17098318213]),
   (917504, [758366755, 1475551419, 2195952046, 2681278548, 5785251975, 7034020082, 10705010823, 11371962503, 12576825493, 12895412701, 12941783565, 14033264752, 15439376505, 15584174621, 16477635158, 16480731639, 17178898784]),
   (933888, [393326640, 2940400178, 4780638720, 5090865576, 5538759094, 7029792945, 7210033182, 7302283721, 8804974820, 9656528988, 11154821342, 11695006124, 13453406686, 16394739928]),
   (950272, [2650812929, 2963296725, 2980225429, 3459268995, 3492885080, 3634634837, 3978334709, 4436623448, 4871721533, 5304984131, 6248632560, 6679568406, 6988009521, 7655813687, 7846633528, 7922024835, 9168867697, 10067521847, 12492968197, 13679759774, 13735440960, 13823410752, 13845528809, 14219817487, 14694998269, 15276802575, 16560300300, 17082556600]),
   (966656, [563183751, 1711509850, 1978916928, 4584534025, 4592894297, 4610638284, 5263986994, 5919240476, 6206660699, 6404841641, 7453303174, 7880311155, 8060477527, 8878411971, 9627017468, 11473588797, 12013724028, 12134195773, 13785755915]),
   (983040, [44065245, 2761089292, 3781181701, 4415807651, 5041861121, 5428617263, 5909979474, 6451032106, 13019250778, 13671481566, 13733290471, 15623872873, 16369418627, 17174798515]),
   (999424, [492040375])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem range2Sparse1_valid :
    range2Sparse1.all (sparseValid 2000001 0 range2Tail) = true := by
  decide +kernel

private def range2Extra1 : List Exception := [⟨2280632, 43, [(2087, 1), (17, 1), (2, 6)]⟩]

private theorem range2Extra1_valid : range2Extra1.all (validException 2000001) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem range2Covered1 :
    Covered 2000001 0 1000000 604 range2Dense range2Sparse1 range2Extra1 := by
  unfold Covered
  decide +kernel

private theorem range2Represents (n : ℕ) (hlo : 2000001 ≤ n) (hhi : n ≤ 3000000) : Represents n := by
  exact block_sound range2Dense_valid range2Tail_valid
      range2Sparse1_valid range2Extra1_valid range2Covered1 n (by omega) (by omega) hhi

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def range3Dense1 : List Base :=
  [⟨[(11, 2), (3, 1), (2, 2)], .all,
     none⟩,
   ⟨[(2, 11)], .all,
     none⟩,
   ⟨[(53, 1), (2, 5)], .all,
     none⟩,
   ⟨[(7, 1), (2, 8)], .all,
     none⟩,
   ⟨[(29, 1), (2, 6)], .all,
     none⟩,
   ⟨[(5, 2), (2, 6)], .all,
     none⟩,
   ⟨[(19, 1), (11, 1), (2, 3)], .all,
     none⟩,
   ⟨[(59, 1), (2, 5)], .all,
     none⟩,
   ⟨[(11, 2), (2, 4)], .all,
     none⟩,
   ⟨[(13, 1), (2, 7)], .all,
     none⟩,
   ⟨[(61, 1), (2, 5)], .all,
     none⟩,
   ⟨[(23, 1), (11, 1), (2, 3)], .all,
     none⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem range3Dense1_valid : range3Dense1.all (validBase 3000001 5000000 739) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def range3Dense2 : List Base :=
  [⟨[(31, 1), (2, 6)], .all,
     none⟩,
   ⟨[(17, 1), (2, 7)], .bits 0x25c640133c38aa9459070aa29383cb2149d430d363719da89a9d2b0e27b409f94c77e66efb7a3887d88aa66fe1167b5999672af3af4abfa4d5de69665c17eac877e1aeab9d7fab2d3a533367f7c5fbf145a39773f6eb79e2e0ea585d2,
     none⟩,
   ⟨[(11, 1), (5, 1), (2, 5)], .bits 0x7398e294c889686239842667dad9cc73cb59e6a5f39847d4b9d96ae719d427f1fade8ee3f95baff5f19ee6769d1b6ae358d725e5ce53c6f1f9536ee5bd0b67feff8febff77d6effaf29ffc7df9dffff6fb9ff67fc59b7adb5dff77ebf,
     none⟩,
   ⟨[(3, 1), (2, 9)], .bits 0x6924934d269249249269b4924d24d249a6925b369349ed9649ee925f3492c9a7db49649ac9e49f4db59a6926b24b249349a6b3c9369ae9b596697c9efb3cd2cb2c9349e492496c964b65924964924b24964b74925dbc92592dd66bf4d,
     none⟩,
   ⟨[(7, 2), (2, 5)], .all,
     none⟩,
   ⟨[(17, 1), (13, 1), (2, 3)], .all,
     none⟩,
   ⟨[(37, 1), (2, 6)], .bits 0x7080a14631900482700c206001a20881021d2348a0aa281c804c810095882407051c64d01308449fa409d62c97110562a5c80ac5a311c33e208030e2cb3c8c6c90817e763a33a3059b6c42442f8f69344a894b40603b24761961784d1,
     none⟩,
   ⟨[(41, 1), (3, 2), (2, 2)], .all,
     none⟩,
   ⟨[(37, 1), (5, 1), (2, 3)], .all,
     none⟩,
   ⟨[(59, 1), (3, 1), (2, 3)], .all,
     none⟩,
   ⟨[(43, 1), (2, 6)], .bits 0x20889108640c24802004804108010110005901002040000080011000082010410408800042328800084404810026102080800100020a50080220400054411000a000000045018002900106112d000804838c2808014004100400200,
     none⟩,
   ⟨[(31, 1), (7, 1), (2, 3)], .all,
     none⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem range3Dense2_valid : range3Dense2.all (validBase 3000001 5000000 739) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def range3Dense3 : List Base :=
  [⟨[(13, 1), (11, 1), (2, 4)], .bits 0x480017088100240813020501008215c015001042120510008042270092809004808041420802009981d0a0400542004000083410028114100054000909460a05400820144080440a800582100414c0008c8000090b0002048c01c42a,
     none⟩,
   ⟨[(19, 1), (2, 7)], .bits 0xb022002c586001801002002001482222102000009c2020802070001451c60015504108341000000000000000000000000000000000000000000000000000000000a880a2a10022608016c010a00002000040008c8041498000608002,
     none⟩,
   ⟨[(41, 1), (5, 1), (2, 3)], .all,
     none⟩,
   ⟨[(29, 1), (11, 1), (2, 3)], .bits 0x2018008000040000090900008004401084002020010000002050040480084004010041841801280020d00004800040408c1020704094200e0010088400020800064300982000110800b220823210800000d4020900020a48401010002,
     none⟩,
   ⟨[(61, 1), (3, 1), (2, 3)], .all,
     none⟩,
   ⟨[(11, 1), (2, 8)], .bits 0x400020a0200010000800000004000080004000000008040280200800110002212000040804820401800202082000144180800010d080022101008029800250001028040000040000980808200022040008408014880040000006800a,
     none⟩,
   ⟨[(17, 1), (7, 1), (2, 4)], .bits 0x20c58142c9116042c2856254c8916ad6ab06cc91e7404781624408d322d68556c589a2c6c7878a5789d16cd5c94e2f9ff300000000000000000000000000000000000000000003db9b1baf8e965ee94fb3d40cb1fbfdff372edd51f1e,
     none⟩,
   ⟨[(41, 1), (2, 6)], .bits 0x210b5cc24089483a210b648801188901710028121cb0b2c8440002144a00082428200008ad00028b002035000e040c0114a004011018102040ec40c,
     none⟩,
   ⟨[(31, 1), (11, 1), (2, 3)], .bits 0x3080220000104008000000000008808000000088400410020000402008a0060440200402600040c4988014000400004800200800000000014894090870000120c01409030000020010140900000008182020000812810000000000,
     none⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem range3Dense3_valid : range3Dense3.all (validBase 3000001 5000000 739) = true := by
  decide +kernel

private def range3Dense : List Base := range3Dense1 ++ range3Dense2 ++ range3Dense3

private theorem range3Dense_valid : range3Dense.all (validBase 3000001 5000000 739) = true := by
  simp [range3Dense, range3Dense1_valid, range3Dense2_valid, range3Dense3_valid]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def range3Tail1 : List Base :=
  [⟨[(7, 1), (5, 1), (3, 2), (2, 2)], .all, none⟩,
   ⟨[(11, 1), (5, 1), (3, 1), (2, 3)], .all, none⟩,
   ⟨[(7, 1), (3, 1), (2, 6)], .all, none⟩,
   ⟨[(19, 1), (3, 2), (2, 3)], .all, none⟩,
   ⟨[(23, 1), (5, 1), (3, 1), (2, 2)], .all, none⟩,
   ⟨[(11, 1), (7, 1), (3, 2), (2, 1)], .all, none⟩,
   ⟨[(29, 1), (3, 1), (2, 4)], .all, none⟩,
   ⟨[(7, 1), (5, 2), (2, 3)], .all, none⟩,
   ⟨[(13, 1), (3, 3), (2, 2)], .all, none⟩,
   ⟨[(17, 1), (7, 1), (3, 1), (2, 2)], .all, none⟩,
   ⟨[(5, 1), (3, 2), (2, 5)], .all, none⟩,
   ⟨[(13, 1), (7, 1), (2, 4)], .all, none⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem range3Tail1_valid : range3Tail1.all (validBase 3000001 5000000 739) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def range3Tail2 : List Base :=
  [⟨[(31, 1), (3, 1), (2, 4)], .all, none⟩,
   ⟨[(23, 1), (11, 1), (3, 1), (2, 1)], .all, none⟩,
   ⟨[(19, 1), (5, 1), (2, 4)], .all, none⟩,
   ⟨[(11, 1), (7, 1), (5, 1), (2, 2)], .all, none⟩,
   ⟨[(43, 1), (3, 2), (2, 2)], .all, none⟩,
   ⟨[(37, 1), (7, 1), (3, 1), (2, 1)], .all, none⟩,
   ⟨[(13, 1), (5, 1), (3, 1), (2, 3)], .all, none⟩,
   ⟨[(11, 1), (3, 2), (2, 4)], .all, none⟩,
   ⟨[(29, 1), (7, 1), (2, 3)], .all, none⟩,
   ⟨[(17, 1), (3, 1), (2, 5)], .all, none⟩,
   ⟨[(17, 1), (5, 2), (2, 2)], .all, none⟩,
   ⟨[(13, 1), (11, 1), (3, 1), (2, 2)], .all, none⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem range3Tail2_valid : range3Tail2.all (validBase 3000001 5000000 739) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def range3Tail3 : List Base :=
  [⟨[(43, 1), (5, 1), (2, 3)], .all, none⟩,
   ⟨[(37, 1), (3, 1), (2, 4)], .all, none⟩,
   ⟨[(43, 1), (7, 1), (3, 1), (2, 1)], .all, none⟩,
   ⟨[(19, 1), (3, 1), (2, 5)], .all, none⟩,
   ⟨[(61, 1), (5, 1), (3, 1), (2, 1)], .all, none⟩,
   ⟨[(23, 1), (5, 1), (2, 4)], .all, none⟩,
   ⟨[(11, 1), (7, 1), (3, 1), (2, 3)], .all, none⟩,
   ⟨[(47, 1), (5, 1), (2, 3)], .all, none⟩,
   ⟨[(29, 1), (11, 1), (3, 1), (2, 1)], .all, none⟩,
   ⟨[(41, 1), (3, 1), (2, 4)], .all, none⟩,
   ⟨[(19, 1), (13, 1), (2, 3)], .all, none⟩,
   ⟨[(5, 3), (2, 4)], .all, none⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem range3Tail3_valid : range3Tail3.all (validBase 3000001 5000000 739) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def range3Tail4 : List Base :=
  [⟨[(13, 2), (3, 1), (2, 2)], .all, none⟩,
   ⟨[(31, 1), (11, 1), (3, 1), (2, 1)], .all, none⟩,
   ⟨[(43, 1), (3, 1), (2, 4)], .all, none⟩,
   ⟨[(37, 1), (7, 1), (2, 3)], .all, none⟩,
   ⟨[(13, 1), (5, 1), (2, 5)], .all, none⟩,
   ⟨[(11, 1), (3, 1), (2, 6)], .all, none⟩,
   ⟨[(53, 1), (5, 1), (2, 3)], .all, none⟩,
   ⟨[(19, 1), (7, 1), (2, 4)], .all, none⟩,
   ⟨[(11, 1), (7, 2), (2, 2)], .all, none⟩,
   ⟨[(17, 1), (11, 1), (3, 1), (2, 2)], .all, none⟩,
   ⟨[(47, 1), (3, 1), (2, 4)], .all, none⟩,
   ⟨[(41, 1), (7, 1), (2, 3)], .all, none⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem range3Tail4_valid : range3Tail4.all (validBase 3000001 5000000 739) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def range3Tail5 : List Base :=
  [⟨[(29, 1), (5, 1), (2, 4)], .all, none⟩,
   ⟨[(59, 1), (5, 1), (2, 3)], .all, none⟩,
   ⟨[(23, 1), (13, 1), (2, 3)], .all, none⟩,
   ⟨[(43, 1), (7, 1), (2, 3)], .all, none⟩,
   ⟨[(11, 2), (5, 1), (2, 2)], .all, none⟩,
   ⟨[(37, 1), (11, 1), (3, 1), (2, 1)], .all, none⟩,
   ⟨[(11, 1), (7, 1), (2, 5)], .all, none⟩,
   ⟨[(31, 1), (5, 1), (2, 4)], .all, none⟩,
   ⟨[(13, 1), (7, 2), (2, 2)], .all, none⟩,
   ⟨[(5, 1), (2, 9)], .all, none⟩,
   ⟨[(23, 1), (7, 1), (2, 4)], .all, none⟩,
   ⟨[(47, 1), (7, 1), (2, 3)], .all, none⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem range3Tail5_valid : range3Tail5.all (validBase 3000001 5000000 739) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def range3Tail6 : List Base :=
  [⟨[(13, 2), (2, 4)], .all, none⟩,
   ⟨[(23, 1), (2, 7)], .all, none⟩,
   ⟨[(17, 1), (11, 1), (2, 4)], .all, none⟩,
   ⟨[(47, 1), (2, 6)], .all, none⟩,
   ⟨[(29, 1), (13, 1), (2, 3)], .all, none⟩,
   ⟨[(47, 1), (11, 1), (3, 1), (2, 1)], .all, none⟩,
   ⟨[(37, 1), (11, 1), (2, 3)], .all, none⟩,
   ⟨[(11, 2), (7, 1), (2, 2)], .all, none⟩,
   ⟨[(41, 1), (11, 1), (2, 3)], .all, none⟩,
   ⟨[(67, 1), (7, 1), (2, 3)], .all, none⟩,
   ⟨[(43, 1), (11, 1), (2, 3)], .all, none⟩,
   ⟨[(83, 1), (3, 1), (2, 4)], .all, none⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem range3Tail6_valid : range3Tail6.all (validBase 3000001 5000000 739) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def range3Tail7 : List Base :=
  [⟨[(47, 1), (11, 1), (2, 3)], .all, none⟩,
   ⟨[(67, 1), (2, 6)], .all, none⟩,
   ⟨[(43, 1), (13, 1), (2, 3)], .all, none⟩,
   ⟨[(71, 1), (2, 6)], .all, none⟩,
   ⟨[(17, 2), (2, 4)], .all, none⟩,
   ⟨[(53, 1), (11, 1), (2, 3)], .all, none⟩,
   ⟨[(73, 1), (2, 6)], .all, none⟩,
   ⟨[(47, 1), (13, 1), (2, 3)], .all, none⟩,
   ⟨[(79, 1), (2, 6)], .all, none⟩,
   ⟨[(19, 1), (17, 1), (2, 4)], .all, none⟩,
   ⟨[(59, 1), (11, 1), (2, 3)], .all, none⟩,
   ⟨[(83, 1), (2, 6)], .all, none⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem range3Tail7_valid : range3Tail7.all (validBase 3000001 5000000 739) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def range3Tail8 : List Base :=
  [⟨[(61, 1), (11, 1), (2, 3)], .all, none⟩,
   ⟨[(89, 1), (2, 6)], .all, none⟩,
   ⟨[(67, 1), (11, 1), (2, 3)], .all, none⟩,
   ⟨[(97, 1), (2, 6)], .all, none⟩,
   ⟨[(71, 1), (11, 1), (2, 3)], .all, none⟩,
   ⟨[(61, 1), (13, 1), (2, 3)], .all, none⟩,
   ⟨[(73, 1), (11, 1), (2, 3)], .all, none⟩,
   ⟨[(101, 1), (2, 6)], .all, none⟩,
   ⟨[(103, 1), (2, 6)], .all, none⟩,
   ⟨[(107, 1), (2, 6)], .all, none⟩,
   ⟨[(79, 1), (11, 1), (2, 3)], .all, none⟩,
   ⟨[(113, 1), (2, 6)], .all, none⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem range3Tail8_valid : range3Tail8.all (validBase 3000001 5000000 739) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def range3Tail9 : List Base :=
  [⟨[(83, 1), (11, 1), (2, 3)], .all, none⟩,
   ⟨[(83, 1), (13, 1), (2, 3)], .all, none⟩,
   ⟨[(149, 1), (11, 1), (2, 3)], .all, none⟩,
   ⟨[(157, 1), (11, 1), (2, 3)], .all, none⟩,
   ⟨[(167, 1), (11, 1), (2, 3)], .all, none⟩,
   ⟨[(139, 1), (2, 7)], .all, none⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem range3Tail9_valid : range3Tail9.all (validBase 3000001 5000000 739) = true := by
  decide +kernel

private def range3Tail : List Base := range3Tail1 ++ range3Tail2 ++ range3Tail3 ++ range3Tail4 ++ range3Tail5 ++ range3Tail6 ++ range3Tail7 ++ range3Tail8 ++ range3Tail9

private theorem range3Tail_valid : range3Tail.all (validBase 3000001 5000000 739) = true := by
  simp [range3Tail, range3Tail1_valid, range3Tail2_valid, range3Tail3_valid, range3Tail4_valid, range3Tail5_valid, range3Tail6_valid, range3Tail7_valid, range3Tail8_valid, range3Tail9_valid]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def range3Sparse1 : List SparseBlock :=
  [(0, [2882679284, 6119739394, 6341836954, 7362191540, 10718642238, 12999430196, 13574910582, 13848601168, 14487474353]),
   (16384, [421917046, 495063658, 1566830798, 2665529917, 3842060474, 3866182187, 6416269515, 7307805116, 7732404333, 9887215799, 13153346106, 14546006298, 16277049971]),
   (32768, [2503008504, 4409307764, 13466870312]),
   (49152, [2977067451, 4573008127, 5593157925, 7978934748, 13090693314, 14790181476, 15732973826, 16909529165, 17001660557]),
   (65536, [1341256096, 2097164817, 3205767356, 3812680242, 5612138977, 6257140368, 6912324097, 8043745392, 11419300213, 12991939150, 13989216788, 15876616324, 16622219577]),
   (81920, [181449428, 1301422348, 1968411236, 4019372396, 4281385059, 6791676135, 10282594461, 10845581568, 11405418983, 11695014060, 14673830613, 14850191478, 16344215779]),
   (98304, [1045475767, 4015190023, 4285722731, 14824018140]),
   (114688, [2611094037, 2815471668, 4338057692, 6438289953, 7605346852, 9187627669, 10753225307, 15555834376, 15801090580, 16861241569]),
   (131072, [1141912092, 2452878008, 2937360492, 7622210052, 7649460731, 8256668229, 8530264656, 8870211816, 9170858438, 9672110698, 13978825304, 14246036118, 16196563309, 17077363101]),
   (147456, [576856302, 4337983999, 8181014918, 8373952997, 9154077094, 10884268738, 11486199989, 12420558948, 16871833941]),
   (163840, [1010000504, 1475445408, 2932068802, 4092752091, 4458648098, 11315265755, 12411998615, 13795160250]),
   (180224, [1496572312, 2726387906, 3148198101, 4146122893, 4403249483, 5642477839, 6587207806, 9467891895, 9754112237, 12760174819, 13410362004, 16606323252, 16968225422]),
   (196608, [1366573323, 3826311660, 3862958297, 6468792732, 7463788862, 9930027470, 12407959932, 14049968715]),
   (212992, [2076299746, 5253423461, 7019245709, 7411393218, 11221082663, 11903578602, 12358570553, 15764385990, 16540398126, 17170457296]),
   (229376, [379834374, 3098620051, 4661170516, 5108674986, 8889188708, 13308785033, 17088692444]),
   (245760, [1281487390, 1322525044, 3335774663, 3445891214, 7264727658, 10677858523, 12046455162, 15034528261, 15576621707, 16261603625, 16528786003, 16585445948]),
   (262144, [393273739, 1142104636, 6439334116, 7475307036, 7868539450, 9223401570, 11359281804, 11523080804, 11737768533, 11919450475, 12291461354, 13080142005, 13476545193, 15572406995]),
   (278528, [637579713, 681755341, 1067483765, 4371571420, 6433169867, 6542123680, 8300557017, 10027577896, 11402313910, 13535269058, 14746263872, 14895075487, 17160999582]),
   (294912, [735060007, 916705798, 1671725061, 3367223592, 6040928748, 7821504707, 8088936534, 8356242076, 10392604843, 11042803768, 12593455366, 15053496914, 16720802389]),
   (311296, [4854960182, 5621543164, 6461530326, 9327165723, 9822146608, 10790006790, 12897730841, 13673480865, 14124524061, 14476779838]),
   (327680, [2691792928, 8848937440, 13781483760, 17156055196]),
   (344064, [2310111939, 3716198801, 4235448432, 5218787596, 7179857920, 7572955325, 9161613772, 10017243788, 10938904977, 11911082176, 13011919311, 14572106143]),
   (360448, [261153180, 3167847044, 4370514634, 5374087543, 8471564480, 9217065326, 13002395897, 14722052721, 15628210698, 16604254295, 16704008278]),
   (376832, [404795926, 1068638419, 2360394291, 5228208230, 9763483979, 10096877751, 12592402603, 13139714456]),
   (393216, [7598448, 1894957579, 8642675077, 9375445124, 10734518772, 11342459471, 15157424400, 15386862294]),
   (409600, [211816790, 1312047208, 1682993748, 4543488135, 5691773033, 6187806967, 6801240525, 7493378613, 7823753668, 9409130740, 12237955600, 17079361569, 17098175070]),
   (425984, [2047070458, 4758495814, 5087740457, 5243023409, 6542316224, 6982746195, 7077220711, 9827307610, 10411450668, 12191875651, 15092212319, 16575107756]),
   (442368, [1020440583, 4864471712, 4902253064, 5452771841, 7454330967, 9731121386, 10002383280, 13588521659, 15780082156]),
   (458752, [158404884, 1686237290, 1902141997, 2680430905, 3356696780, 4962914935, 6175256732, 8903569768, 9685725348, 12048183958, 15575634286, 16583230107]),
   (475136, [1758564583, 2836537391, 4180721955, 5589168837, 5721228001, 7718666767, 10226041329, 14958985758, 15639720323]),
   (491520, [1744040507, 3662930487, 3922731732, 6041141663, 7689457860, 9901728419, 11207233554, 13482603205, 15934455890]),
   (507904, [117629114, 704983290, 4605616433, 5219017132, 5791404259, 6456152556, 10437783653, 11161264690, 12554699444, 12742349209, 13618909241, 15188628020, 16082063819, 17038364987]),
   (524288, [1173373075, 1539342961, 4157743399, 8717865397, 9694330900, 13673779681, 16067375603, 16581201971]),
   (540672, [142889137, 274784845, 1257345120, 2879648469, 3518070936, 4696604856, 5452694161, 5504000684, 9048342900, 10879103163, 11706556441, 12311355956, 14292148861, 15937557184]),
   (557056, [1003626708, 3992011307, 9799025183, 11353231976, 12065972387, 13743731288, 15246303746]),
   (573440, [603021323, 5784191097, 7199744005, 9197265064, 9549500963, 9628151950, 12030325308, 12843311761, 13151404094]),
   (589824, [1449144893, 4380078124, 5232423101, 5633000153, 5743063700, 6368101004, 7462761108, 7884382363, 13037073036, 14588068538, 14902554658, 15022957099, 15840862904]),
   (606208, [1130390062, 1687163567, 2384634278, 3715264619, 5722137167, 6818938896, 7822385682, 14852035097, 16320094425]),
   (622592, [748733109, 2028085277, 3308433496, 3333583315, 5505028678, 7996494109, 8524013823, 9808433218, 10983997907, 13170172506, 15340831342, 17045921962]),
   (638976, [79819314, 524312873, 1540362951, 3071369439, 5144441509, 5386785167, 5642440872, 11316482218, 12294746471, 12782280782, 13743735128, 14162071749, 14969487537, 16643084666, 16777420801]),
   (655360, [2425565375, 3907334813, 4111766188, 5653078283, 8355410042, 9192067453, 10088542420, 10743718605, 11217961093, 11840647465, 12800180491, 15102820835]),
   (671744, [883171862, 1899028728, 3129221178, 4988330231, 8408555907, 9486512848, 11144462473, 11229282852, 11610202778, 14876160600]),
   (688128, [572527286, 895496654, 2451820901, 4005884009, 5541826692, 7752503436, 10328731878, 13458555443, 13572825370, 16072778385, 16287543767]),
   (704512, [885289698, 2117214387, 2243108904, 2306220096, 3066044537, 6701457936, 6993191047, 7125131891, 8324694115, 12284186776, 13237478042, 15377367727]),
   (720896, [5903642670, 8389661164, 9751859785, 9953177834, 14376026430, 16448176165]),
   (737280, [4342374535, 5563777669, 6103982740, 7079215792, 8470474941, 8580608363, 9134248011, 12854592147, 13229887695, 14804934800, 16193167960, 16261521474, 16542343546]),
   (753664, [733294984, 1202827912, 1702932881, 2031116655, 2717954721, 2840637463, 6587404789, 7952605233, 11328950569, 14751371321, 15716118570, 16333677084, 17114890773]),
   (770048, [4205089077, 5063770119, 5724349048, 7392600182, 8549220780, 12693168191, 13778391634, 16646398083, 17108684825]),
   (786432, [1095880791, 1178730709, 1807831385, 2612163080, 2794582463, 6072574256, 7425106127, 12314530197, 13842444780, 14899262156, 15874732163, 16070484541, 16693334538]),
   (802816, [713044657, 1978822827, 6857908226, 7161807254, 13704921702, 14297493523, 14901432547, 16427217093]),
   (819200, [1932534424, 5057364699, 7946134005, 9078579830, 11374104848, 12311376423, 12632252443, 12717400522, 15231668770, 15894585598, 16401142415]),
   (835584, [1020391956, 1100091743, 4439966262, 6325018657, 7204823723, 9424605906, 9913507917, 12225486931, 14436933802, 15396298984, 16912691468, 17145409952]),
   (851968, [796041403, 4333789719, 7292010718, 7664050503, 9377497531, 10378940917, 12120616987, 12845142118, 13383111187, 16216515087, 16656888263, 16880136581]),
   (868352, [304206021, 2353013330, 4157731108, 5750526306, 6108037628, 11609932481, 11666706989, 14444192416, 15539040328, 16276001302, 16404062249, 17174913304]),
   (884736, [2002874638, 2149831205, 2396004487, 5411819612, 6512804552, 7179989632, 8752509448, 13512007757, 14664438348, 15387873940, 15424729454, 16075817112, 17041502937]),
   (901120, [2079465536, 7052804749, 7411696242, 7771128480, 9522323628, 9818075224, 10183016560, 12452921945, 13430227001, 13716533788]),
   (917504, [181461159, 905019984, 2201006680, 6886076491, 8983330856, 9125057214, 10406133778, 10907312822, 13109346957, 14718869975, 16412361321, 16592712346]),
   (933888, [1413739090, 3291537560, 4244812321, 4959773269, 8145383825, 8310051236, 8401195554, 8813289943, 8912978338, 10337968835, 11282702705, 15066079441, 15402590895, 16717734379, 16922276294]),
   (950272, [351277168, 525615492, 890400943, 3372302778, 4462764570, 8188575983, 8811213368, 12038783244, 13630836880, 13836017736, 15656587747, 16027541956]),
   (966656, [711987936, 1347429047, 1364259503, 1647477368, 5305876761, 5699306003, 12422513315, 14340386953, 15215911488, 16879010284]),
   (983040, [216019358, 4931556027, 5150732410, 6032568479, 7013155505, 7346582077, 8741024266, 8815538416, 9262330095, 9922969808, 11089985882, 11207283258, 12496007380, 13472207514, 13534028328, 13974598144, 16491053723]),
   (999424, [711106622, 2642440282, 2787176885, 3384967705, 3719307720, 7081095575, 8282960200, 11589112386, 13721694861, 14587895817]),
   (1015808, [3510645378, 6765502642, 6823088536, 9845137415, 12446912750]),
   (1032192, [1913769996, 5825966345, 5886959741, 9863184462, 11546128504, 13575025078, 15761228107]),
   (1048576, [336650927, 1049625223, 4561563773, 8941256827, 12894560447, 13076955728, 15382803022, 15813673567]),
   (1064960, [1716732231, 2220933198, 5474664996, 7608807498, 11753489063, 12103999755, 14400352452, 15951065810]),
   (1081344, [17912015, 1844805888, 3788603479, 5456802521, 6264332749, 7601287324, 9318887643, 10628370705, 13557133903, 13971521609]),
   (1097728, [733082232, 937554462, 3369214356, 7955645144, 8472502938, 9673371836, 10428367100, 10664272437, 10903441534, 14470607121]),
   (1114112, [3076575397, 5469651466, 8489451930, 8697147950, 9338757557, 9851469896, 10282721662, 10700845108, 13365428741]),
   (1130496, [749912072, 959500320, 2068062802, 5683331714, 6818116286, 12248420799, 13876953766, 13878038552, 17057231347]),
   (1146880, [1579409750, 5576405197, 7273976015, 7495246425, 8302727645, 8452780308, 9324994599, 11671793808, 14314160803]),
   (1163264, [437281359, 1260597397, 2073059967, 2484216495, 3783434817, 3850449418, 4104532325, 9980391965, 11264053549, 14028943939, 14252421738, 15659590157, 15947931935, 16813920931]),
   (1179648, [763412522, 895537842, 2797838786, 4566573752, 4760850738, 5483008247, 6312558805, 6431093284, 7050682930, 11668734609, 11993706517, 14987595991, 16786825503]),
   (1196032, [748941766, 1306611901, 2051313938, 3826307108, 4759814536, 5527322896, 5625651287, 8707695073, 9302163595, 10371743939, 10481942914, 11152703641, 11593081210, 12400714021, 15927927021]),
   (1212416, [1179697188, 2685599916, 4865651137, 5507166729, 6384837119, 7571026034, 9438237324, 11449459024, 12522254702, 14774747142, 15369232719, 15561089201, 16719609892]),
   (1228800, [793829943, 3635454099, 7280513403, 8153780822, 8840626507, 10814066847, 13616832821, 15538127205]),
   (1245184, [119816646, 538017804, 2409726069, 3888218754, 4665385052, 4877988370, 9214230899, 9613402394, 12592648572, 13397905471, 13467918786, 13853831586, 14462071489, 14495596826, 14577385934]),
   (1261568, [3906261047, 4507058870, 4963197111, 5227491804, 7391511020, 13595034231, 13696503949, 14997942288, 15334494490, 15979421968]),
   (1277952, [1212440674, 5359284827, 6360674933, 10618151246, 13654557182]),
   (1294336, [2312409684, 3027247728, 3230789839, 3366179061, 3470889086, 3656393280, 6996181162, 7740653789, 9921786317, 13177500331]),
   (1310720, [5951726201, 7791976688, 9031450828, 10104087209, 12657668272, 13472403546, 13487878811, 13566615558, 13598110314, 14557684419, 16869741041]),
   (1327104, [17912207, 130163090, 1067549189, 1989194332, 3741417569, 7286760151, 7594893384, 9315730066, 10479714709, 11706548889, 12983754926, 15816745529, 16000426259, 16198460049, 16717627475]),
   (1343488, [104935817, 1403322598, 2724339742, 2736922853, 2949694132, 6106165307, 7490118048, 7943242160, 8031162835, 8934117738, 9352368395, 10333986976, 12114391119, 14693945639, 15207592179]),
   (1359872, [2544099445, 11801849883, 13740548705, 14868865641, 16366264418]),
   (1376256, [823144988, 1646506070, 1882386856, 1957831032, 2803950181, 7771193411, 9938502366, 10707026472, 12002099902, 12646993972, 13486944365, 13584572936, 16588677225]),
   (1392640, [1025700150, 4407304243, 9078731253, 9449894610, 11139321984, 11671748851, 14288183909, 15452021258, 16439656926]),
   (1409024, [4705268043, 4708167709, 7630868660, 8753570169, 10461725215, 10776354980, 10855145665, 11014275617, 11924664825, 14005838260, 14482940018, 15869419886, 16901046349]),
   (1425408, [1174745210, 3266707699, 3958653259, 4496376202, 4792074710, 6598783372, 8010129835, 8362672171, 10180752007, 13074751780, 13666250991, 14525973191, 14931747482]),
   (1441792, [355725411, 1364210311, 1745978031, 2611012181, 3719303672, 4696858784, 7132418342, 8352006756, 9383846164, 10595070129, 10969416071, 15160316165]),
   (1458176, [75510465, 6256861403, 8631886481, 10031735291, 10745094203, 12616753610, 14183166589, 15070392722, 15388012931, 15620890988, 15656288808]),
   (1474560, [1648365570, 3877737078, 5397025320, 5523964178, 6560141786, 8689611419, 8826966605, 9412031089, 9591328920, 12269527444, 13584360147]),
   (1490944, [1806700856, 3134206516, 3139723285, 7069524334, 7348519489, 9179316486, 9503343179, 10378920098, 10747007267, 12177240276, 12545417913, 12592394943, 12696285401, 13885502054]),
   (1507328, [1991254568, 2084728994, 3937702056, 5356347849, 10101043212, 13998625293, 15630164238]),
   (1523712, [2804146437, 3449024671, 5029016121, 5474885943, 7852924956, 11487154248, 13981798829, 15053607218]),
   (1540096, [998257258, 1148518896, 9572479052, 10963021952, 11487163000, 12121592006, 12955222280, 15136203395, 15348146455, 16744808956, 16808821237]),
   (1556480, [6570537174, 7379980381, 11758002804, 13428342990, 14356304392, 15894642702]),
   (1572864, [1388634178, 4018336250, 5790367777, 7730352642, 8986300725, 11998900771, 15497155123, 16849789047]),
   (1589248, [664801622, 1017143590, 1340334461, 1641074707, 6087233799, 7275029141, 7880319379, 8682254961, 8779948567, 10425000622, 11548106772, 12586307843, 12796883306, 14376116509]),
   (1605632, [1227891299, 2358468799, 2647712436, 3503452407, 6253875641, 6664995145, 11764232536, 13396901969, 17001693214]),
   (1622016, [419823921, 3218084471, 5437059375, 6719279169, 8202211358, 9620844896, 12373418161, 14328856895, 16500474426, 16730075800, 16809824859, 17114866198]),
   (1638400, [2884911499, 7509148284, 8449585525, 9254871157, 9812623582, 10189132068, 11362619826, 12193063362, 15436431999]),
   (1654784, [1543782522, 2117099928, 2452664899, 3254919226, 3628077241, 3846295689, 3899949456, 4492235106, 4731199962, 6293692469, 6356824798, 7086448702, 7677927797, 10962108973, 11685617866, 14909841960, 15979508171, 16239362355, 16392393391]),
   (1671168, [146968834, 4524875864, 5232652862, 7985164544, 8032252297, 10143080668, 11999166520, 14379131407, 14507098355, 16586400422]),
   (1687552, [7110402471, 7839334882, 9726861449, 11371905556, 13835207334]),
   (1703936, [3043017006, 3503456263, 5641364105, 7628403219, 8904683682, 10744840411, 11242856982, 12175057288, 13453406686, 13518274937, 16048648540, 16242450469]),
   (1720320, [338755611, 756162639, 1394705062, 3403711134, 4101066827, 6943797710, 8532324559, 10093646046, 12544225352, 13052719841, 15679750655]),
   (1736704, [956461201, 1053909687, 1376784911, 4379939287, 4738667171, 5320483446, 5344731580, 5528117521, 7475384479, 7590887787, 7889666538, 9811735223, 10888581786, 11117298053, 12134207602, 14967631909, 15512744053, 16999559794, 17056182918]),
   (1753088, [1540415700, 1776386205, 2116108614, 3513037037, 5063692500, 5368754177, 7822557890, 9137389590, 10496532678, 12974064268, 14794363492]),
   (1769472, [271880312, 2804170901, 4458603106, 5993882162, 7019475246, 8309194761, 9514828325, 10014998816, 10628469297, 12744650965, 13050732829, 13816070353, 14034281034, 15424651886, 16157647516, 16708288798]),
   (1785856, [2799952286, 3271696433, 3350458376, 6744711274, 9883935382, 14582596248]),
   (1802240, [310636714, 1411670629, 1914970677, 2009231650, 6240330304, 6932296179, 7854977171, 10836041853, 11233403036, 11981168966, 12164747891, 17093066844]),
   (1818624, [463650838, 1104151135, 1260438134, 2074202709, 4563538490, 5176873275, 5245256038, 7976595504, 8083521575, 9749787126]),
   (1835008, [3067130548, 4860449096, 6527578156, 8934007274, 10019283272, 16927503072]),
   (1851392, [292561232, 524406866, 1049670335, 3810578653, 4418859310, 6564147297, 6794023387, 6888300828, 10167017985, 10280316994, 11103613511, 11409740391, 12038869151, 14101340418]),
   (1867776, [757125294, 1784758589, 2470670418, 4991234570, 6847304310, 9432145992, 11766170132, 12704620841, 13974630496, 15516033479]),
   (1884160, [266343134, 6761226714, 11164287088, 12705759959, 13533004406, 14067778266, 15883883054, 16423928139]),
   (1900544, [1232220400, 3264430092, 4968157446, 5724434648, 7923130394, 8036643297, 11685552746, 12548317883, 14693699716, 15615529497]),
   (1916928, [11922334246, 13143982795, 13757575354, 13794042328, 14767469123, 15041970647, 16403050611]),
   (1933312, [2931900905, 3529700030, 5027033349, 5533397407, 7863320883, 7931514946, 10359214352, 11390710336, 13467918786, 15732854817, 16343191702, 17138147722]),
   (1949696, [1685254544, 3761287875, 7341138332, 8000668277, 8110785104, 8666505948, 11663454648, 12265206444, 14051095153]),
   (1966080, [709087273, 2486366616, 3949019613, 4260503616, 4365275184, 4543660063, 7959945248, 8328847600, 8819704540, 10372571753, 12659666988, 13472207265, 15789785718, 16350548028]),
   (1982464, [704901185, 830554849, 3448934943, 3542209029, 4571795585, 8129626319, 9701507785, 11208368556, 12875657883, 14630826639, 15826219255, 16587563688]),
   (1998848, [895656573])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem range3Sparse1_valid :
    range3Sparse1.all (sparseValid 3000001 0 range3Tail) = true := by
  decide +kernel

private def range3Extra1 : List Exception := [⟨3429689, 522, [(1777, 1), (17, 1), (2, 6)]⟩]

private theorem range3Extra1_valid : range3Extra1.all (validException 3000001) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem range3Covered1 :
    Covered 3000001 0 2000000 739 range3Dense range3Sparse1 range3Extra1 := by
  unfold Covered
  decide +kernel

private theorem range3Represents (n : ℕ) (hlo : 3000001 ≤ n) (hhi : n ≤ 5000000) : Represents n := by
  exact block_sound range3Dense_valid range3Tail_valid
      range3Sparse1_valid range3Extra1_valid range3Covered1 n (by omega) (by omega) hhi

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def range4Dense1 : List Base :=
  [⟨[(2, 11)], .all,
     none⟩,
   ⟨[(17, 1), (2, 7)], .all,
     none⟩,
   ⟨[(23, 1), (11, 1), (2, 3)], .all,
     none⟩,
   ⟨[(13, 1), (11, 1), (2, 4)], .all,
     none⟩,
   ⟨[(3, 3), (2, 6)], .all,
     none⟩,
   ⟨[(5, 3), (2, 4)], .all,
     none⟩,
   ⟨[(37, 1), (2, 6)], .all,
     none⟩,
   ⟨[(11, 1), (7, 2), (2, 2)], .all,
     none⟩,
   ⟨[(29, 1), (11, 1), (2, 3)], .all,
     none⟩,
   ⟨[(19, 1), (2, 7)], .all,
     none⟩,
   ⟨[(43, 1), (2, 6)], .bits 0x30403d83e37c1b0fd87c6de3a3fd1f8fe82c62e171e4178c785c6b6131df958ddc7639c351b19ecf7c773ff3b9fe9767a8512fd1fc3d9b666e7f1ff2f4ffd7f7fc7719827e6ddcb7f87fdffbfeafcdfbee77dffaea7dd87a2f7b7f6bff5647bf7f7f8ffbbff8f77bff3fedfd7eefddf3f977ffe66ccfbbe,
     none⟩,
   ⟨[(11, 1), (2, 8)], .bits 0xfece19b93e49a0e409857278dfb973312804f01f70f2e7dffbe37de3a1dd3bf6de9e89f21741a5ecb7b7f4f71f92ef152ebdc69693be769f7bfb7fe7647793d6fe7ddebb5c3daab4db16f6676bd55cddbfd5f36b6fdbb9cffd7bfdef9bdd6bd08eae87b25e33c5457b2574bf19f7ebdcd51cf588ee7fdb,
     none⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem range4Dense1_valid : range4Dense1.all (validBase 5000001 8000000 954) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def range4Dense2 : List Base :=
  [⟨[(31, 1), (2, 6)], .all,
     none⟩,
   ⟨[(41, 1), (2, 6)], .all,
     none⟩,
   ⟨[(53, 1), (5, 1), (2, 3)], .all,
     none⟩,
   ⟨[(31, 1), (11, 1), (2, 3)], .bits 0x29c6a6a2c6a94b68ef29eda146a6e5c6a9cf4aef09cf2f06a6ac0c8887256b69c72fe6a68f4a21cf67caa8cca7c1c4a18a6bef49af07c2eecf8da9a94dcd688eafe6066f0be9ef25a7c8cf0fc7d4e79afaef4e9fcf9fcd75fdbdf6f7bf4f77c3ce7bd3756fe7f7ff9ef6bddffedfdb3abb4511ffe7e960e,
     none⟩,
   ⟨[(11, 1), (7, 1), (3, 1), (2, 3)], .all,
     none⟩,
   ⟨[(47, 1), (5, 1), (2, 3)], .all,
     none⟩,
   ⟨[(41, 1), (3, 1), (2, 4)], .bits 0x904021820104b04020828904b04020920904b0402092090490412192090410c12992094410412896092412d121920924124128960925125125820926124724c209a4124125820ba49b412482c926d2412482cda49a61a5d249a7f0412492c93498e72db2c9749ad16d9b49e59ac9749ef93cba49a59b49,
     none⟩,
   ⟨[(13, 2), (2, 4)], .bits 0x23004301020348300b8243a64997413248215a33d0801ab753a188a18985cb23921412b651004183c1c648605961d305d226d2a58040d900c32acac8804609e0b8836061c0e2f143208370ec0201aa885801e0586a93c07a60549036f17e417dc365f53955851994cd36ef18bad72eb8db4b68ddbc8376,
     none⟩,
   ⟨[(29, 1), (11, 1), (3, 1), (2, 1)], .all,
     none⟩,
   ⟨[(11, 1), (7, 1), (2, 5)], .bits 0x2c81408a09106050cb83044024505091060c1018205000020c081c004083124a2a1f2840930716da1d0b40b03ac430180852180991491e217081d6b1ae11a64909122408c01070a1020718e0214088138c1af46840192e844a00284081072c181ba472838a45ba9221c1b25b9539152bfba80294692506c,
     none⟩,
   ⟨[(47, 1), (2, 6)], .bits 0x8810c80044280305192c840f6423b30580020800622012014ad44142628806c10070404847bc20e58a26c81661ed241485868460255c12f1966e82f22008350880e8d0b256891d910130b4da7da5a5008a00189a502609e0db5642de81642f6c1040c821916138892ba69d82849d1a99240a053045042,
     none⟩,
   ⟨[(11, 1), (3, 1), (2, 6)], .bits 0x8208201041249208209248240049249000249249041249248009240241249240200001241049209208249241041249048009251251209249209049249049249048241249240249248208241249269249209249249041209240249249201041248208249049249249241249249248208249249048208240,
     none⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem range4Dense2_valid : range4Dense2.all (validBase 5000001 8000000 954) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def range4Dense3 : List Base :=
  [⟨[(53, 1), (2, 6)], .bits 0x402802000020000500dd1001f0000020c2080022b08009042840c2820080850100100002014822012048020684001001004602204800080429810040c08c1440050400800400880400c08200000018000041020080218c410740928100098040108000890014102004840c008120801110165,
     none⟩,
   ⟨[(23, 1), (2, 7)], .bits 0x5102100c85000009008404344808000208001000a4240213500811410c452002001000000108800100128202005009004800804018028a6c04282c08842301521805c000104c58500004111aa0248811357300c029821bf9c7828708ec5b1581814101052921850400000810195c08a900161000020,
     none⟩,
   ⟨[(17, 1), (7, 1), (2, 4)], .all,
     none⟩,
   ⟨[(19, 1), (13, 1), (2, 3)], .all,
     none⟩,
   ⟨[(37, 1), (3, 1), (2, 4)], .all,
     none⟩,
   ⟨[(19, 1), (11, 1), (2, 4)], .bits 0x5400800081020000140000210030010052000002a00802013001040092004000c40d20181000a2880c90200028084010040010132002000024360001100e10800014220402090020e1101c20020810001000412068000080408800c80008080014841100002d800c041122a05a08020005000010,
     none⟩,
   ⟨[(23, 1), (5, 1), (2, 4)], .all,
     none⟩,
   ⟨[(43, 1), (7, 1), (2, 3)], .bits 0x1a00420208180040406200081a2040e0220248902048a0122248982848e0320208907048ca62a21a187048c872621a9838409872641a882c44a876840ad016d28e92d41cda4ade84025e08188e9e8886d60ad112dd859b1f49d9bb408dbb752998305cadeb964bdefc59833e956e5631d1ff1687fd5b3e5,
     none⟩,
   ⟨[(3, 5), (2, 3)], .bits 0x129300129300808300928001801201b00321320021020320201121301361121361121060320261324061365341164265325365161124241324125365105364321240165241324041b0112106d12526d324a45364820365a2c26d84ca6da6c269a24949a2884024cb6cb49b69968b60a0d36c929a0d90024,
     none⟩,
   ⟨[(17, 1), (11, 1), (2, 4)], .bits 0x180040c112c000640889081402220a804201404a40000010000800001303020001040001020000a2200428081294020048000204062200801c20220110f0402208a01d4104c04316216011fc0a446c241306070400000148709110040810000000000200c602023580602890ee01510e540080150862908,
     none⟩,
   ⟨[(41, 1), (7, 1), (2, 3)], .all,
     none⟩,
   ⟨[(11, 2), (5, 1), (2, 2)], .bits 0x84200842008400084200842008060084200802008420044a0284200042008422284200842c00420084220042109401084200842109621084210800000c21004213848108425084210842008420084280c421084610082088020280010842008401084318a401004210042100423084210842308021884,
     none⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem range4Dense3_valid : range4Dense3.all (validBase 5000001 8000000 954) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def range4Dense4 : List Base :=
  [⟨[(37, 1), (11, 1), (2, 3)], .bits 0x40410100004000000010010a084200401140008200400a0800050004000004900104019200011010800482880901010101008015000000010000000040000801000180010082402882000800000000100080032804804405000004440288000000290008c08021101000320a02060000000000a080000,
     none⟩,
   ⟨[(23, 1), (13, 1), (2, 3)], .bits 0x300040400808000218102420043c624a5c085850161a103420047828080c5a10502622305c44442a0849554a1241060710514904144a09550c10515707044d0b01585e43550d1c414a0e525f59011e6a537d39f7d1c7ab7749ceeda7259d7dff4f9b47b3320faa847e25594f8c9b113d35ffadab3d7f6,
     none⟩,
   ⟨[(19, 1), (3, 1), (2, 5)], .all,
     none⟩,
   ⟨[(11, 1), (5, 2), (2, 3)], .bits 0x1004021216102180000001240703823251021110a344402242f24442d08040c4c4f00067c022c142315082804184c1c601c1023441e00100c78490158276471203805324c015a34240865150c700b483f1020b845dbefa009511147e04849b0ad7169e85c167581459381bf6c580ce449d87f27bc,
     none⟩,
   ⟨[(19, 1), (7, 1), (2, 4)], .all,
     none⟩,
   ⟨[(59, 1), (2, 6)], .bits 0x400000400004800908010100a0040000800000000000000140101220000000000000400081001400006c0840010000000800120400000000000240001140000808000241400000000028020140202101420000000000008000080800001002000800000200024000214028083403a002020180040000,
     none⟩,
   ⟨[(41, 1), (11, 1), (2, 3)], .bits 0x2001020020040000802200000200000000000002108002001102804000800001002004000000d00000009000008001000000040082000020140020000000248803004c0885001001000250080000090008020880c230000400110000000040000000040400002009024082000001000014000000000,
     none⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem range4Dense4_valid : range4Dense4.all (validBase 5000001 8000000 954) = true := by
  decide +kernel

private def range4Dense : List Base := range4Dense1 ++ range4Dense2 ++ range4Dense3 ++ range4Dense4

private theorem range4Dense_valid : range4Dense.all (validBase 5000001 8000000 954) = true := by
  simp [range4Dense, range4Dense1_valid, range4Dense2_valid, range4Dense3_valid, range4Dense4_valid]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def range4Tail1 : List Base :=
  [⟨[(5, 1), (3, 4), (2, 2)], .all, none⟩,
   ⟨[(7, 1), (5, 1), (3, 1), (2, 4)], .all, none⟩,
   ⟨[(19, 1), (5, 1), (3, 2), (2, 1)], .all, none⟩,
   ⟨[(13, 1), (11, 1), (3, 1), (2, 2)], .all, none⟩,
   ⟨[(29, 1), (5, 1), (3, 1), (2, 2)], .all, none⟩,
   ⟨[(7, 2), (3, 2), (2, 2)], .all, none⟩,
   ⟨[(5, 2), (3, 2), (2, 3)], .all, none⟩,
   ⟨[(13, 1), (7, 1), (5, 1), (2, 2)], .all, none⟩,
   ⟨[(61, 1), (5, 1), (3, 1), (2, 1)], .all, none⟩,
   ⟨[(17, 1), (3, 3), (2, 2)], .all, none⟩,
   ⟨[(31, 1), (5, 1), (3, 1), (2, 2)], .all, none⟩,
   ⟨[(13, 1), (3, 2), (2, 4)], .all, none⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem range4Tail1_valid : range4Tail1.all (validBase 5000001 8000000 954) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def range4Tail2 : List Base :=
  [⟨[(19, 1), (5, 2), (2, 2)], .all, none⟩,
   ⟨[(53, 1), (3, 2), (2, 2)], .all, none⟩,
   ⟨[(5, 1), (3, 1), (2, 7)], .all, none⟩,
   ⟨[(23, 1), (7, 1), (3, 1), (2, 2)], .all, none⟩,
   ⟨[(7, 2), (5, 1), (2, 3)], .all, none⟩,
   ⟨[(47, 1), (7, 1), (3, 1), (2, 1)], .all, none⟩,
   ⟨[(11, 1), (5, 1), (3, 2), (2, 2)], .all, none⟩,
   ⟨[(67, 1), (5, 1), (3, 1), (2, 1)], .all, none⟩,
   ⟨[(7, 1), (3, 2), (2, 5)], .all, none⟩,
   ⟨[(13, 2), (3, 1), (2, 2)], .all, none⟩,
   ⟨[(17, 1), (5, 1), (3, 1), (2, 3)], .all, none⟩,
   ⟨[(31, 1), (11, 1), (3, 1), (2, 1)], .all, none⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem range4Tail2_valid : range4Tail2.all (validBase 5000001 8000000 954) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def range4Tail3 : List Base :=
  [⟨[(7, 3), (3, 1), (2, 1)], .all, none⟩,
   ⟨[(43, 1), (3, 1), (2, 4)], .all, none⟩,
   ⟨[(37, 1), (7, 1), (2, 3)], .all, none⟩,
   ⟨[(13, 1), (5, 1), (2, 5)], .all, none⟩,
   ⟨[(59, 1), (3, 2), (2, 2)], .all, none⟩,
   ⟨[(11, 2), (3, 2), (2, 1)], .all, none⟩,
   ⟨[(23, 1), (3, 1), (2, 5)], .all, none⟩,
   ⟨[(53, 1), (7, 1), (3, 1), (2, 1)], .all, none⟩,
   ⟨[(7, 1), (5, 1), (2, 6)], .all, none⟩,
   ⟨[(17, 1), (11, 1), (3, 1), (2, 2)], .all, none⟩,
   ⟨[(47, 1), (3, 1), (2, 4)], .all, none⟩,
   ⟨[(29, 1), (5, 1), (2, 4)], .all, none⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem range4Tail3_valid : range4Tail3.all (validBase 5000001 8000000 954) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def range4Tail4 : List Base :=
  [⟨[(59, 1), (5, 1), (2, 3)], .all, none⟩,
   ⟨[(61, 1), (5, 1), (2, 3)], .all, none⟩,
   ⟨[(37, 1), (11, 1), (3, 1), (2, 1)], .all, none⟩,
   ⟨[(59, 1), (7, 1), (3, 1), (2, 1)], .all, none⟩,
   ⟨[(31, 1), (5, 1), (2, 4)], .all, none⟩,
   ⟨[(13, 1), (3, 1), (2, 6)], .all, none⟩,
   ⟨[(19, 1), (11, 1), (3, 1), (2, 2)], .all, none⟩,
   ⟨[(53, 1), (3, 1), (2, 4)], .all, none⟩,
   ⟨[(13, 1), (7, 2), (2, 2)], .all, none⟩,
   ⟨[(5, 1), (2, 9)], .all, none⟩,
   ⟨[(23, 1), (7, 1), (2, 4)], .all, none⟩,
   ⟨[(47, 1), (7, 1), (2, 3)], .all, none⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem range4Tail4_valid : range4Tail4.all (validBase 5000001 8000000 954) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def range4Tail5 : List Base :=
  [⟨[(67, 1), (5, 1), (2, 3)], .all, none⟩,
   ⟨[(41, 1), (11, 1), (3, 1), (2, 1)], .all, none⟩,
   ⟨[(17, 1), (5, 1), (2, 5)], .all, none⟩,
   ⟨[(7, 3), (2, 3)], .all, none⟩,
   ⟨[(59, 1), (3, 1), (2, 4)], .all, none⟩,
   ⟨[(43, 1), (11, 1), (3, 1), (2, 1)], .all, none⟩,
   ⟨[(71, 1), (5, 1), (2, 3)], .all, none⟩,
   ⟨[(11, 2), (3, 1), (2, 3)], .all, none⟩,
   ⟨[(13, 1), (7, 1), (2, 5)], .all, none⟩,
   ⟨[(73, 1), (5, 1), (2, 3)], .all, none⟩,
   ⟨[(61, 1), (3, 1), (2, 4)], .all, none⟩,
   ⟨[(53, 1), (7, 1), (2, 3)], .all, none⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem range4Tail5_valid : range4Tail5.all (validBase 5000001 8000000 954) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def range4Tail6 : List Base :=
  [⟨[(29, 1), (13, 1), (2, 3)], .all, none⟩,
   ⟨[(23, 1), (11, 1), (3, 1), (2, 2)], .all, none⟩,
   ⟨[(3, 1), (2, 10)], .all, none⟩,
   ⟨[(67, 1), (3, 1), (2, 4)], .all, none⟩,
   ⟨[(31, 1), (13, 1), (2, 3)], .all, none⟩,
   ⟨[(29, 1), (7, 1), (2, 4)], .all, none⟩,
   ⟨[(41, 1), (5, 1), (2, 4)], .all, none⟩,
   ⟨[(59, 1), (7, 1), (2, 3)], .all, none⟩,
   ⟨[(83, 1), (5, 1), (2, 3)], .all, none⟩,
   ⟨[(13, 1), (2, 8)], .all, none⟩,
   ⟨[(11, 2), (7, 1), (2, 2)], .all, none⟩,
   ⟨[(71, 1), (3, 1), (2, 4)], .all, none⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem range4Tail6_valid : range4Tail6.all (validBase 5000001 8000000 954) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def range4Tail7 : List Base :=
  [⟨[(61, 1), (7, 1), (2, 3)], .all, none⟩,
   ⟨[(31, 1), (7, 1), (2, 4)], .all, none⟩,
   ⟨[(73, 1), (3, 1), (2, 4)], .all, none⟩,
   ⟨[(17, 1), (13, 1), (2, 4)], .all, none⟩,
   ⟨[(7, 1), (2, 9)], .all, none⟩,
   ⟨[(29, 1), (2, 7)], .all, none⟩,
   ⟨[(43, 1), (11, 1), (2, 3)], .all, none⟩,
   ⟨[(79, 1), (3, 1), (2, 4)], .all, none⟩,
   ⟨[(37, 1), (13, 1), (2, 3)], .all, none⟩,
   ⟨[(11, 2), (2, 5)], .all, none⟩,
   ⟨[(61, 1), (2, 6)], .all, none⟩,
   ⟨[(73, 1), (7, 1), (2, 3)], .all, none⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem range4Tail7_valid : range4Tail7.all (validBase 5000001 8000000 954) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def range4Tail8 : List Base :=
  [⟨[(47, 1), (11, 1), (2, 3)], .all, none⟩,
   ⟨[(41, 1), (13, 1), (2, 3)], .all, none⟩,
   ⟨[(67, 1), (2, 6)], .all, none⟩,
   ⟨[(43, 1), (13, 1), (2, 3)], .all, none⟩,
   ⟨[(71, 1), (2, 6)], .all, none⟩,
   ⟨[(17, 2), (2, 4)], .all, none⟩,
   ⟨[(53, 1), (11, 1), (2, 3)], .all, none⟩,
   ⟨[(73, 1), (2, 6)], .all, none⟩,
   ⟨[(47, 1), (13, 1), (2, 3)], .all, none⟩,
   ⟨[(79, 1), (2, 6)], .all, none⟩,
   ⟨[(19, 1), (17, 1), (2, 4)], .all, none⟩,
   ⟨[(59, 1), (11, 1), (2, 3)], .all, none⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem range4Tail8_valid : range4Tail8.all (validBase 5000001 8000000 954) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def range4Tail9 : List Base :=
  [⟨[(83, 1), (2, 6)], .all, none⟩,
   ⟨[(61, 1), (11, 1), (2, 3)], .all, none⟩,
   ⟨[(89, 1), (2, 6)], .all, none⟩,
   ⟨[(67, 1), (11, 1), (2, 3)], .all, none⟩,
   ⟨[(97, 1), (2, 6)], .all, none⟩,
   ⟨[(71, 1), (11, 1), (2, 3)], .all, none⟩,
   ⟨[(73, 1), (11, 1), (2, 3)], .all, none⟩,
   ⟨[(101, 1), (2, 6)], .all, none⟩,
   ⟨[(103, 1), (2, 6)], .all, none⟩,
   ⟨[(107, 1), (2, 6)], .all, none⟩,
   ⟨[(79, 1), (11, 1), (2, 3)], .all, none⟩,
   ⟨[(109, 1), (2, 6)], .all, none⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem range4Tail9_valid : range4Tail9.all (validBase 5000001 8000000 954) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def range4Tail10 : List Base :=
  [⟨[(89, 1), (11, 1), (2, 3)], .all, none⟩,
   ⟨[(127, 1), (2, 6)], .all, none⟩,
   ⟨[(97, 1), (11, 1), (2, 3)], .all, none⟩,
   ⟨[(107, 1), (11, 1), (2, 3)], .all, none⟩,
   ⟨[(11, 3), (2, 3)], .all, none⟩,
   ⟨[(131, 1), (11, 1), (2, 3)], .all, none⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem range4Tail10_valid : range4Tail10.all (validBase 5000001 8000000 954) = true := by
  decide +kernel

private def range4Tail : List Base := range4Tail1 ++ range4Tail2 ++ range4Tail3 ++ range4Tail4 ++ range4Tail5 ++ range4Tail6 ++ range4Tail7 ++ range4Tail8 ++ range4Tail9 ++ range4Tail10

private theorem range4Tail_valid : range4Tail.all (validBase 5000001 8000000 954) = true := by
  simp [range4Tail, range4Tail1_valid, range4Tail2_valid, range4Tail3_valid, range4Tail4_valid, range4Tail5_valid, range4Tail6_valid, range4Tail7_valid, range4Tail8_valid, range4Tail9_valid, range4Tail10_valid]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def range4Sparse1 : List SparseBlock :=
  [(0, [805421170, 9549411216, 10128245531, 12081721941, 13012972181, 14646686170, 16668496330]),
   (16384, [2351276437, 6453183029, 8821813575, 9573610357, 11599716942, 15114330490, 16186991111, 16668213346]),
   (32768, [1397813575, 2828059535, 6373560638, 7873904887, 8698045344, 12284420547, 14307921959, 14634070610, 15849271347]),
   (49152, [3073478968, 5400351037, 5903614654, 6318912005, 6557901518, 9726792133, 11507286910, 15507673220]),
   (65536, [529862879, 5589086550, 6255182580, 9458331993, 10863489594, 10876105378, 13628641380, 16736465503]),
   (81920, [342913891, 7682199869, 10053853778, 10245972243, 12271821712, 12337791549, 15983838056]),
   (98304, [2311242513, 2336371570, 3405886177, 8099516537, 11575566912, 12781416775, 13764993483, 16223605377]),
   (114688, [1608581677, 5106897198, 5750390866, 6142796310, 8549180220, 11571417544, 11637453301, 12587249746]),
   (131072, [3003175625, 4662362429, 5034336844, 12136407245, 16939950152]),
   (147456, [3932336974, 10124055376, 10251030545, 11981140325]),
   (163840, [2885824794, 5172961463, 6402879637, 7961874500, 10445111711, 12659876364, 14845931726, 16916815908]),
   (180224, [2041950835, 4319535632, 4911543178, 8540763052, 8548114993, 8613356141, 8702226663, 10262508216, 12288274816, 14823731428, 15209644767, 15250682138, 15848608326]),
   (196608, [160546972, 14045811411, 17042825783]),
   (212992, [205893714, 743723140, 1537336166, 8692805989, 10437538357, 11200020572, 12672152164, 14968569928, 15182648155, 16173572922]),
   (229376, [4514439820, 7263678491, 10780557679, 12452016728, 13395653436]),
   (245760, [4478836875, 6671188230, 10749055624, 12736352982]),
   (262144, [9624973348, 11004949019, 11140498177, 17033245257]),
   (278528, [513814669, 1047675232, 3787505922, 5440025290, 6153151138, 7354933565, 11044967108, 13241430745, 13511184727, 14039531732, 15338885522]),
   (294912, [779202891, 1304789090, 7932641287, 9829597341, 10034004879, 13617124053, 15402586647]),
   (311296, [1505125272, 3263574897, 5402599745, 8184393812, 9989869808, 10166046720, 16189014832]),
   (327680, [3882931112, 8391790696, 12731203940]),
   (344064, [21020946, 1172472670, 3771851124, 4167360813, 5104578857, 5203129037, 5517820222, 9195057947, 12107002389, 12686934499, 13478588510, 13871964340, 14388686893, 14815686668]),
   (360448, [3972145305, 5430719091, 6003450324, 6805602838, 7016071648, 9411072699, 12795896339, 17111744539]),
   (376832, [104931505, 541385209, 4681159386, 7271080557, 9148203657, 10285494676, 11887755343, 16411505251, 17148465941]),
   (393216, [603214267, 1292165466, 2396184692, 4547781519, 13088572005, 15196152377, 16611873622]),
   (409600, [2269282313, 4591001877, 6780334901, 12537856267, 12716192576, 14551179591]),
   (425984, [5215862941, 8267080594, 8812286681, 14882583020, 15046353268]),
   (442368, [3868361436, 6202589352, 7203836810, 7905293140, 15674474537, 15781389014, 16476467900, 17008009970]),
   (458752, [3839124172, 4282737266, 8227459694, 8865862539, 11769561777, 13364245407, 13858333121, 14025765098, 15016780175, 16242594309]),
   (475136, [3287659136, 7808799536, 8169586715, 9654608507, 9742431080, 11576594625, 12237164909, 15912243248, 16695440110]),
   (491520, [232067559, 1749037890, 3487756317, 5626991054, 7039283599, 10036040200, 11830186246, 13860216997, 14557733043, 17100189858]),
   (507904, [539160853, 2099626038, 2152858372, 2943492912, 5503123553, 5837505088, 7406203472, 11267027043, 16391463521]),
   (524288, [120599392, 544358512, 1447367058, 9736344196, 11931930776, 13306536629, 13980733512, 15147025223]),
   (540672, [2342711830, 5268153242, 11418259772, 12041859969, 15053394170, 16631558699]),
   (557056, [5361512863, 6224364057, 6443688716, 7865520295, 12441408279, 15752024285]),
   (573440, [2677346332, 2891035191, 4924231893, 7380210558, 8625693334, 11551515089, 12564308445, 14190571796]),
   (589824, [417444382, 1764065605, 4838232493, 5976171000, 6671409430, 7627588261, 9352389067, 9895792743, 10792280649, 12141814707, 14557565235, 16024350942]),
   (606208, [16888602, 114443172, 335667329, 350368061, 878953262, 2273366529, 3931189320, 4753289331, 7884309232, 9142685963, 14674834075, 15018942712, 16761869164]),
   (622592, [4681159393, 9745711118]),
   (638976, [2323828753, 2440372331, 6477148268, 7350870885, 8086991738, 8768230221, 12129198331, 12887105622, 13113688486, 15454024310]),
   (655360, [1589924345, 1776300293, 2451936182, 3500372454, 6855905781, 8092963749, 8557765551, 13087559919, 13299102584, 16705196296]),
   (671744, [811705197, 6044131826, 6672273480, 9331380611, 15292535057, 15906086924, 16223621777]),
   (688128, [669184014, 1838256604, 3969233151, 6494991173, 6605132643, 6646227350, 7191229154, 8140202707, 12258046150, 12525633599, 15197134887, 16169144953, 16188010838, 17137259115]),
   (704512, [3304309504, 5185237799, 12626117244, 14330171606]),
   (720896, [2498040029, 3911344509, 6732947588, 6801207533, 8107602673, 9839948522, 10626412622, 10865693622]),
   (737280, [1893986718, 4985041221, 13657751575]),
   (753664, [731194204, 7113875642, 13864464909, 15704859119]),
   (770048, [5256704695, 7736594945, 9047433593, 15068299414, 15912317675, 16310788280]),
   (786432, [1933820217, 1965212205, 3726746405, 8885740117, 9336533001, 10748051878, 12070212331, 13992301153, 16348442819]),
   (802816, [196419891, 2031215084, 8202306173, 10932597653, 12936704492, 13285565293, 14260969850]),
   (819200, [1521537592, 1686302849, 2271515214, 3337827035, 3510968498, 5081539421, 6924009475, 7547822494, 9492852992, 9988911662, 10252989133, 12004340554, 12442505237]),
   (835584, [1452385119, 2232660636, 3308368792, 5576470830, 6054707741, 6876566206, 7748022827, 8157012547, 11060457949, 12262150525, 13342183570, 14412820655, 14620402443]),
   (851968, [460468656, 11791425543, 12140675125, 15701521246, 15937413136, 16337166690]),
   (868352, [7381029467, 14492689012, 14901646264, 16697713298]),
   (884736, [109203889, 3035640240, 4330864981, 5218897959, 8506060905, 9439641606, 10398834743, 13025731070, 17108677410]),
   (901120, [4993470741, 5088833896, 10388394056, 16904229239]),
   (917504, [85995910, 2998214675, 8754913364, 9512993505]),
   (933888, [742514706, 865178044, 1383178907, 2248331386, 3098636828, 3623010840, 4706148874, 8949690911, 9455059692, 12601921734, 15716151362]),
   (950272, [853856989, 916722485, 5852434996, 6280167671, 13298152053, 16489919350]),
   (966656, [11041698326, 16615879533, 16892740109]),
   (983040, [1065681066, 6441734400, 9549447955, 11556692679, 15672120133]),
   (999424, [838005291, 5103611971, 6330442212, 12118753655]),
   (1015808, [1992397529, 2164290258, 2564104391, 8580510528, 9582219269, 10476340019, 10478715260, 12973031922]),
   (1032192, [106266692, 2677047524, 4111528335, 9033633984, 9798230202, 15167795212, 15926997751, 16383140234]),
   (1048576, [2241143452, 4955755053, 6262190449, 7852835452, 11442377466, 12458590799]),
   (1064960, [5149888859, 5844812150, 9218101656, 11888931413, 12919612268, 15081808352, 16044331668, 17063690732]),
   (1081344, [352354577, 3692180012, 5278544589, 6545547350, 8676012062, 9848541281, 11654206022, 12402700530]),
   (1097728, [561303760, 1043427883, 6453085062, 7009910948, 7491179233, 7610745382, 9237967397, 12288414128, 13279363249, 13861310851]),
   (1114112, [1956962965, 3098693699, 6864167621, 8959468369, 14474637822, 14757670966]),
   (1130496, [4642398931, 6973362214, 8587932170, 9376698718, 14653903603]),
   (1146880, [979481101, 1901261460, 3697594701, 4491154035, 4695679762, 4836143506, 8123470536, 8840880283, 10366329773, 11772510600, 11876279198, 17042682471]),
   (1163264, [2306151211, 2349908839, 3463557872, 5653934146, 9991029313, 11075072341, 12208755635, 12288356508, 12825243979, 13029716806, 14794551300, 14892159573, 15392240048, 17138241777]),
   (1179648, [7454478503, 8775643628, 8926633999, 14963494974]),
   (1196032, [4808892614, 13789917715]),
   (1212416, [1925252009, 3583267103, 9752072201, 10428195679, 10915922453, 12285149541, 15062934311, 16233115935, 16892891485]),
   (1228800, [2268226364, 3358957907, 6089314496, 6845239506, 6965727683, 7662093160, 14151942321, 15880684343]),
   (1245184, [961557167, 4377092765, 5960151145, 6729892037, 9471820263, 10709258692, 11549261838, 12487614788, 12896490291, 16277176707]),
   (1261568, [396550790, 1305842087, 3548528657, 5185409564, 6983906105, 8116310425, 12561994553]),
   (1277952, [2416058842, 5705547999, 8146669855, 8861728888, 10526708635, 13683212863]),
   (1294336, [268632346, 694280270, 4427195134, 7256158313, 7846523755, 9421575027, 11476996684, 13701866195]),
   (1310720, [2004075056, 4627554420, 6923976979, 8211501803, 10450453150, 12287660526, 15773864128, 16496263410]),
   (1327104, [2043920743, 2148594156, 2507158227, 3737416610, 8964457007, 10254131896, 11549070174]),
   (1343488, [815985573, 2000797866, 2370175497, 4550050579, 4601291634, 6069555442, 11354296834, 13642076694]),
   (1359872, [5742055913, 10466017556, 15546503349, 16217371353]),
   (1376256, [1122386270, 2559795372, 3770826969, 11729400405, 12995027244, 16709304672, 17083736082]),
   (1392640, [3052736576, 5166486016, 12559855694, 16385188710]),
   (1409024, [239227097, 1617220078, 2493526806, 3548488385, 10163994996, 12671337385, 14456820008, 16204747598]),
   (1425408, [2320830775, 5057618539, 13359190569, 14101582161, 15004217956]),
   (1441792, [3917586609, 6228579217, 6245425810, 9809539624, 12980568691, 14673858638, 16142110742]),
   (1458176, [1428513398, 7141138470, 7331680993, 8012312703, 12513853741, 13007831639]),
   (1474560, [3086053607, 3618689563, 4022653218, 7144071252, 7501562486, 11672933154, 11975947131, 12135453092, 12324229439, 12773938029, 13718655744]),
   (1490944, [164958375, 5090902560, 5173686662, 6185910611, 10700038194, 14635221175, 15295959219, 16286863810]),
   (1507328, [292701067, 2137051925, 2149720694, 3605319774, 4146303238, 4945150802, 10176704703, 16125391446, 16172470528, 16565650253]),
   (1523712, [4261729146, 4859294389, 6454137464, 13132575106]),
   (1540096, [1297404516, 6261199400, 12354675533, 13741957919]),
   (1556480, [1640005662, 1714471520, 7575994791, 8531321418, 9611260102, 13140021795, 15682515850, 16560283948, 16820552076, 16930672694]),
   (1572864, [1173495808, 2289238288, 2906829394, 4453511579, 6209806870, 10074870042, 11377099566, 12912353478]),
   (1589248, [296992808, 1052038035, 5295571749, 6446964962, 6572806809, 13933839274, 14393811895]),
   (1605632, [4211135281, 7440830521, 7587812178, 10099052595, 12048282437]),
   (1622016, [263336648, 1878016867, 2433810639, 4478518160, 5151765135, 7943057828, 8269136254, 8986632806, 9332433010, 13227799368, 15970005261]),
   (1638400, [709169938, 2985337464, 9328419154, 10074730985, 10869780622, 12946071910, 13965267469, 14452732107, 15485424153, 16654712899]),
   (1654784, [1931875062, 4086583772, 5410701402, 6584353035, 8918249887, 9980346990, 10986053959, 11900481636]),
   (1671168, [1398964686, 2232582476, 2257977980, 3698357075, 4603302550, 5351932841, 8926880239, 9618957188, 15340774189, 16203698911]),
   (1687552, [1233179561, 1773236368, 2024854080, 5747258231, 7381246571, 10882171701, 13420933723, 15645959044, 16007774661]),
   (1703936, [3027333123, 3394703559, 7204086237, 14493544877, 15838920812]),
   (1720320, [810918807, 3812745801, 5067891084, 11688628376, 12644888840, 13371637882, 13393707236, 14646649594, 15155421732]),
   (1736704, [46387329, 4138831923, 6270595801, 9193165152, 15129006242]),
   (1753088, [50524897, 1105383741, 2483253770, 6924083411, 8336499501, 11280773549, 13647311160, 14464209653, 15669117744, 16688452040]),
   (1769472, [3487953677, 4022583897, 4938117956, 5510414363, 6452949422, 7391727932, 7917900571, 9079632651, 15782236808]),
   (1785856, [2266080095, 4395839786, 6771057500, 10240590606, 14685553220, 15601819771]),
   (1802240, [520196801, 4483805286, 13144986106, 15678455825, 16093933753]),
   (1818624, [741589187, 1676886784, 1974666008, 6004257406, 6285258905, 7297233195, 7400992790, 8091976308, 9074639454, 12173271836, 13104406671, 13347337140, 16067440947]),
   (1835008, [4918063141, 9322070613, 11439026983, 11747516888, 13298188534, 16035885284, 16195601127]),
   (1851392, [221426264, 1557287079, 3260035804, 8021811237, 9792966835, 11900625111, 12252893380, 16487821393]),
   (1867776, [341984174, 4689424673, 6204518843, 6702605178, 7316234412, 13060330160, 16536285557]),
   (1884160, [158442315, 746729969, 1262535386, 4845715463, 6399566768, 8485229266, 13496619568, 13844402891, 16413413964]),
   (1900544, [8585023560, 10490069410, 11406475566, 12853555877, 14023999533, 15518228576]),
   (1916928, [124924171, 2320605207, 2818675258, 3368173721, 3531878458, 5189514148, 5445394591, 5954109981, 7471276092, 9487569826, 10166280640, 10606678019, 15377404236, 16372629661, 16756588802]),
   (1933312, [10633398, 719463261, 1372967399, 6554751507, 6594847404, 8243228823, 8267010857, 9023181287, 10628489393, 10806984854, 11080433904, 11311022239, 12253978861, 12986765999, 15321079907]),
   (1949696, [1048589185, 8253379216, 8909844591, 16515179373]),
   (1966080, [7294087689, 9533763986, 9999630465, 11216814092, 15391388302, 15897797343]),
   (1982464, [5927752212, 6928048928, 8391844707, 10997465930, 15675199895]),
   (1998848, [5631185382, 5923549391, 14769648116, 14857417436, 15052694264, 15854777114]),
   (2015232, [3438383899, 3931447492, 4143100288, 5029323161, 7696732482, 8251339487, 9721385048, 11040772527]),
   (2031616, [5924642853, 7934964139, 9643766684, 10495247004, 12983714014, 13613015213, 14757708662, 15154267017, 16359895901, 16805879880]),
   (2048000, [627274253, 5244322492, 10261680597, 17131950405]),
   (2064384, [1502753180, 3195220480, 6396314529, 6788535133, 7092675513, 9438233399, 16718827985, 17017672452]),
   (2080768, [193089633, 957591932, 5088825791, 5997949426, 9856946801, 9904189956, 16796442693]),
   (2097152, [336700332, 853635234, 6512845592, 8098201651]),
   (2113536, [288587939, 374465463, 2655097225, 4299477737, 10181988446, 14549131459, 16218534344, 16545628243]),
   (2129920, [5183213760, 8196083857]),
   (2146304, [160617375, 8496795915, 9298919586, 9994121544, 10768142804, 13153473265, 13668319507, 14998938506, 15264223796]),
   (2162688, [1697808451, 2273493738, 2726605386, 4296163356, 5236772901, 5859758089, 10033975868, 11688526752, 15469834732]),
   (2179072, [80024002, 3052777792, 6061830964, 8101613789, 8236630048, 9075437720, 11571183843, 13279408513, 15428808734, 15802184382, 17019773067]),
   (2195456, [3164713589, 7096873825, 9075667408, 10271048323, 10498355977, 12562010562, 15877677197]),
   (2211840, [1166148426, 1219682664, 2991682331, 3676496133, 5576634798, 6083105471, 7136981070, 16042275640, 16300225308, 16759734491, 17047802710]),
   (2228224, [1140134528, 2845848125, 3348246655, 4707250668, 12219241220, 13006639314, 15994077591, 16608497979]),
   (2244608, [1728066346, 2142450504, 2475754332, 2548355774, 8119456379, 8367825282, 9242292701, 12247535994, 13304468185, 13904225122, 14982108082, 16468202396]),
   (2260992, [3047473574, 4271911557, 6526443690, 8720077001, 10471326373, 10833158248, 10914960191, 16205885947]),
   (2277376, [1735532592, 4436676880, 4979688287, 5132882331, 5905687258, 6188904845, 7151551314, 8892027489, 10029912404, 11593220513, 14147650434]),
   (2293760, [564256981, 3668255366, 6493885292, 9629388992, 10083201501, 10261557509, 13328732427]),
   (2310144, [773239343, 1160786715, 2277683353, 2849227524, 5026988182, 5953958430, 7237378845, 10477564529, 10851987927, 13067456701, 13198741779]),
   (2326528, [9385853387, 9602953597, 12514861200, 15805546764]),
   (2342912, [12073485077, 13124321801]),
   (2359296, [2056409180, 3357553070, 7441932316, 7550005722, 8603669095, 10493444907, 12405854720, 13165048264]),
   (2375680, [866525926, 1753416337, 2928726959, 11396026770]),
   (2392064, [2150918, 1139815024, 4311781729, 7389422160, 8254730858, 9126928570, 13861249336, 15080809213, 15345054069]),
   (2408448, [1635918250, 11962572849, 14620696875, 17042822055]),
   (2424832, [916791861, 1718862059, 3339039201, 3810869910, 7302615369, 8353137094, 8458027173, 8909799959, 9548743109, 10162016552, 11045945469, 12044038210, 12672184612, 15929119224]),
   (2441216, [1583567481, 2196943355, 6065013529, 9673425535, 10498519682, 10522813091, 15147012596]),
   (2457600, [669311501, 5375107949, 5539639296, 7347523856, 15249547435, 15771983983, 16684266032]),
   (2473984, [2676142794, 4266844292, 5635154510, 6545281873, 14534423236]),
   (2490368, [1519571391, 3483382669, 4545786091, 6798024867, 7339180379, 13493097033]),
   (2506752, [2998002024, 7948272233, 8624685068, 9206776025]),
   (2523136, [828690510, 2685415967, 4600496568, 6183546931, 6193992488, 10910860151, 11175006476, 12902740388, 13103034785, 14166454477, 14478049563, 15830635100]),
   (2539520, [578957969, 1492218036, 2614481044, 4077056289, 8538649503, 10646204812, 14143554394, 14468555085, 16097841233]),
   (2555904, [4632637877, 6353641992, 9685708956, 15573868617, 15979459435, 16999612497]),
   (2572288, [5304942819, 5902545428, 9158447421, 9363919109, 10137727249, 11511460710]),
   (2588672, [979509389, 2498769160, 5788291409, 6357659776, 6858912551, 8166421113, 9097765129, 10764927317, 11030098160, 11334390684, 15540007849, 16578171557, 17066635330]),
   (2605056, [3179524497, 3997524137, 5680399052, 9018069578, 12585378022, 14997848939]),
   (2621440, [1155682781, 6855962694, 6903058576, 11270214406, 12716265664, 14330159925]),
   (2637824, [2398196315, 6880768861, 12241088941, 15920660832]),
   (2654208, [281072482, 8341610659, 13510971899, 15057740401]),
   (2670592, [479310399, 2059506585, 5767320409]),
   (2686976, [946975179, 4631662796, 4666277981, 6618985233, 7179694284, 10270994819, 13517258984]),
   (2703360, [568492094, 11194917481, 14126580314, 14426448061, 15084827453]),
   (2719744, [219378060, 2250293606, 5032239227, 6563230643, 8110882976, 12669227958, 13767147964, 15484658592]),
   (2736128, [802476711, 2800050526, 4312986540, 5311107816, 7512195209, 9325040471, 9956618555, 13237367066]),
   (2752512, [1878139744, 5620564250, 6199247322, 11622662329, 13431542204, 14385587112]),
   (2768896, [4977942739, 5081633630, 5874369205, 16352788819]),
   (2785280, [2334311349, 2381558528, 6200549996, 11080380968, 11939189126, 12825526640, 13004550966, 16314138957]),
   (2801664, [3651350742, 4602294572, 10678886833, 11730559555, 14205251971, 14683316963]),
   (2818048, [608354850, 1112551580, 1193640325, 3575759301, 5699129419, 7214412490, 12445659348, 12461466050, 12980528051]),
   (2834432, [256901727, 3215254262, 5656338966, 13003485795, 16016053109]),
   (2850816, [2183147838, 2249281863, 3843224380, 4846834077, 5910917924, 13067489550, 16045666734]),
   (2867200, [1298256418, 2943357840, 11626647554, 16833982573]),
   (2883584, [1648468098, 3441689526, 5404697189, 7908467341, 9733963908, 12904837960, 16071631419, 16851776304]),
   (2899968, [24433360, 371208942, 902017026, 1458618867, 11308994767, 13107516082, 14961185113, 16583561840]),
   (2916352, [882245820, 4148306802, 4823601329, 8683573404, 10621272127, 12015686184, 12909121995, 13043605947, 13902131526, 15717294964]),
   (2932736, [2822943602, 5295321517, 9324045154, 9531839013, 10493113251, 10923028732, 11954099114, 14543844129, 15898616390]),
   (2949120, [1946263722, 2015506469, 2320781508, 2708611888, 6583361613, 9676280393, 10499584519, 11128812215, 11462385944, 12969124513]),
   (2965504, [495317297, 3159544375, 5844799886, 7365533793, 11468415036, 14946738653]),
   (2981888, [796016747, 1966469304, 3463799088, 3841143200, 4125102782, 5495734492, 6121779629, 6244586232, 6286308156, 6326379087, 7487021394, 12224635462, 12738195606, 13965005358, 17063633607])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem range4Sparse1_valid :
    range4Sparse1.all (sparseValid 5000001 0 range4Tail) = true := by
  decide +kernel

private def range4Extra1 : List Exception := []

private theorem range4Extra1_valid : range4Extra1.all (validException 5000001) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem range4Covered1 :
    Covered 5000001 0 3000000 954 range4Dense range4Sparse1 range4Extra1 := by
  unfold Covered
  decide +kernel

private theorem range4Represents (n : ℕ) (hlo : 5000001 ≤ n) (hhi : n ≤ 8000000) : Represents n := by
  exact block_sound range4Dense_valid range4Tail_valid
      range4Sparse1_valid range4Extra1_valid range4Covered1 n (by omega) (by omega) hhi

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def range5Dense1 : List Base :=
  [⟨[(5, 1), (2, 9)], .all,
     none⟩,
   ⟨[(11, 1), (2, 8)], .all,
     none⟩,
   ⟨[(3, 2), (2, 8)], .all,
     none⟩,
   ⟨[(11, 1), (7, 1), (2, 5)], .all,
     none⟩,
   ⟨[(43, 1), (2, 6)], .all,
     none⟩,
   ⟨[(29, 1), (11, 1), (2, 3)], .all,
     none⟩,
   ⟨[(47, 1), (2, 6)], .all,
     none⟩,
   ⟨[(13, 2), (2, 4)], .all,
     none⟩,
   ⟨[(23, 1), (2, 7)], .all,
     none⟩,
   ⟨[(31, 1), (11, 1), (2, 3)], .all,
     none⟩,
   ⟨[(17, 1), (11, 1), (2, 4)], .all,
     none⟩,
   ⟨[(19, 1), (11, 1), (2, 4)], .all,
     none⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem range5Dense1_valid : range5Dense1.all (validBase 8000001 13000000 1207) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def range5Dense2 : List Base :=
  [⟨[(37, 1), (11, 1), (2, 3)], .all,
     none⟩,
   ⟨[(41, 1), (2, 6)], .all,
     none⟩,
   ⟨[(11, 2), (5, 1), (2, 2)], .all,
     none⟩,
   ⟨[(53, 1), (2, 6)], .bits 0x105e815dbabc52ea713cef596abf1222a558a7d4b8375aa3c77e8fddeabd92bac366ab8d7ae50fb8c3462d0bee3d5139b7696b7bce7ddb9bbf3fed68ee3cd5e3ff698d556eb59fd19d6aad7ffc71d4f30ab1a7d4166fd6d3c6777fffbeff9a25e388a12bfcdefb7d78adb7ddbab2717db5efbb7a,
     none⟩,
   ⟨[(7, 3), (2, 3)], .all,
     none⟩,
   ⟨[(23, 1), (3, 1), (2, 5)], .all,
     none⟩,
   ⟨[(59, 1), (2, 6)], .bits 0x8e4100a303a007084c2180b612e403204a020c30d801a6094803001497100608441286b5849441110048cdb6272cc3308441c422c10143298451310081bc04b84a52980021a12100c11862081707c0b44968f904a4e4613188a4a38098676125e000204a0092811cddc52a803405c5a008485e010284b022db64e2c03000d40464524780c834574a1af589f516713171004b12e332a2,
     none⟩,
   ⟨[(11, 2), (2, 5)], .bits 0x40800110024548a81081510b080c0c066008418c58414da000b168220000b104400929201a010d2a6c382804401000040004140800530005481c02006c8003a040620c805a241a80009b8019136c183a20860780006074884809028520b490001048002c52201c20024230800402c002281182a1f0060104b52c428818241e80e310230042c04189cc411042800255080800112810241,
     none⟩,
   ⟨[(17, 1), (11, 1), (3, 1), (2, 2)], .all,
     none⟩,
   ⟨[(41, 1), (11, 1), (2, 3)], .bits 0x561100800206008510059402c30412001104504535a5860302807426650144271610c007a201450155d202d33263412380063492100100328150a4054530e43082c6b014152334401404129005020740045447146590e00222424595208300085893a0adcc0d1d3900864856c0e218db420040129406a1512241dc00b93734b80080463df44d675965609c3cb872024a2076ba840437a,
     none⟩,
   ⟨[(19, 1), (11, 1), (3, 1), (2, 2)], .bits 0x104124004100120024120100404524201104126034120120024120310104524006106124024120120024724300106124024120124434130520124126616107124034120120424124100904d240259249240b4920920d24b24d0c904d268a792492c0b49359289249a5324924dac924932925924924905da5d24c379369bc734924b209f4934b2cd24b24f24b3c924924924964fae9269,
     none⟩,
   ⟨[(11, 1), (3, 3), (2, 3)], .bits 0x28260809361020041b28340a25041b2430020d101a25220105321028260909361120241b28341a25849b2c34822d969a2532930db21a29a68909360128a49329361a25049b2c348a2d969b2532830db21a2da4890d969128b69b29361b25a49b24a49829969b2d32932db69228b69b0db69368b6db69365b6da4db25b4d86c941b6d16cb4db6db6db6db6db6cb6db6db6db4db6db6db6,
     none⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem range5Dense2_valid : range5Dense2.all (validBase 8000001 13000000 1207) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def range5Dense3 : List Base :=
  [⟨[(29, 1), (2, 7)], .bits 0x42031061900000000040802122e221230022194800000000200890c02200150a650030221190410100800021222020002091804030840002c04032b82040246004201a000011c8044029c00800268000021000004220e08188416048c0c0b71c400186c009852b8006483671004134144a32814000d09001a8000410f279a3424186200610081040a00008e00360032005105048000110,
     none⟩,
   ⟨[(61, 1), (5, 1), (2, 3)], .all,
     none⟩,
   ⟨[(61, 1), (2, 6)], .bits 0x220040b200008800040c0120000008450400400000008035a080403008060010000100114080128100030101040000a0400204518004014840004626090401132000040020002a2000400002043049400402221880000c0c0492c2840982011010018041000140011500044081100400008000a544224540019202100002201010320808824a0079c2c0444c0002220848828051,
     none⟩,
   ⟨[(53, 1), (3, 1), (2, 4)], .bits 0x2480692052402480692412c024804b24324024804ba4934024804904d2482480698c924824804904964826806904964825904b0492c82490c98c96d924904904d2092490492493093c9049349289a69049249a0924904934b24924d04d24925924924924924924524d249a492492492c9249249,
     none⟩,
   ⟨[(13, 1), (2, 8)], .bits 0x5ae9828050c2402f201549295a2a41038cb510aa16856a2e716e704c06685acaccac106179219a01deae46aa5cbd56a5b4a05cac9ae8568811098a1604a0c10152c2c483403872e914a51,
     none⟩,
   ⟨[(29, 1), (13, 1), (2, 3)], .bits 0x1020000060026060027210005200300900680068614a5040005011200000780840620030210a7019301b10480040420a794301205130091248086043022141809208301309208380a30a1802080a1020018ab802802a0a111080000221201128bb00022a318299b8a728a70a1808d4daa5f1d08e35222063a3f9426036a01ccaedd4652f71eaf9f8502005fbedda94783159702c75ea35,
     none⟩,
   ⟨[(53, 1), (7, 1), (2, 3)], .bits 0x4001000008702040010000083430400104040c3060400100143874604000001428106050010004081060500100251814000001060c2810220201020c0a342412010224291628120512140a322c022902042a0520002522040b34280a2526160e1028402942446f1020534d66000a902442f5220caa52a252a762054c1e2246150ac4181420719903271e102044c5826522762366a5134f,
     none⟩,
   ⟨[(43, 1), (11, 1), (2, 3)], .bits 0x10000100002100000000120000020000060002180420000018820001000004850000000800000000000400000000080220840804000600010004000000803401900701012100008002928410120000a020810000ac07200001010009000419000500c000080482a0208000808000008030948281600cb90114010002000102088000100000000480201100060008291201aa400020820,
     none⟩,
   ⟨[(37, 1), (11, 1), (3, 1), (2, 1)], .bits 0x48001a49041e08049e00049201068205068a01248045f08041a2824960096924107830d268401249051a0834923896924115c301268609a59071e4d049618269641d4d241478a0d258671f49051f2834961877d24157d34d25872d759445a4d34962ca49e6b14934f77e70d24fe5fb5d07feff2cb6dd64dfd79db24927867d37be65669ed963a65fb6bfcf36b66974dfcd36966bafd7cb,
     none⟩,
   ⟨[(2, 12)], .bits 0x80001804a02120000002000200120240040800800a00000000600280002800040011400808000200000000048880500022003880010200004000001020000040009400000200020000000020c04000c0010080801000030000000000820310000400000612c0020000a00100800700080000100000200000004400000040a000000000020800000001000,
     none⟩,
   ⟨[(67, 1), (5, 1), (2, 3)], .bits 0x4000c4000c4040c48008485084040c4050840018401084041c4010c4c5184811c4450c4018c4c51c01188505180010840d1c011884a1183939852109019984211d253884210c2490842108851484319cb41884219c0110842118811084310cd13484719cd510857198c134c4299a439df47b2ac6d1a473bc4b1ac4e31e777034617e461f67677d6b38c7771e4a168d271ec31beef79c6,
     none⟩,
   ⟨[(31, 1), (13, 1), (2, 3)], .bits 0x102a011208184102011a004043003821010820620001180813421010310241404121011a101205601001184a346b315010584106552a65496928162a4110101204223c080128296e2a0c01027d000000000000000000000000000000000000000000000000000000000000000000000000000598ec26eb6bdc218448894f859280a5200ca104890941000452c1a8c0030009010aa96a93,
     none⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem range5Dense3_valid : range5Dense3.all (validBase 8000001 13000000 1207) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def range5Dense4 : List Base :=
  [⟨[(47, 1), (3, 1), (2, 4)], .all,
     none⟩,
   ⟨[(23, 1), (7, 1), (2, 4)], .all,
     none⟩,
   ⟨[(31, 1), (2, 7)], .bits 0x800040000000000000000101000000800c000000004000000002400000004000040000000800000204000100002000042280000000000418000000400200000020000010020002800000000004100020003408010000200010000000000004008800000220c800840104c000200008540005141080800800000410000003000200800000400a080002000000040200880,
     none⟩,
   ⟨[(17, 1), (13, 1), (2, 4)], .bits 0x8200500010000880000080004080000000800400200200080080200000010000000010000800408000000000040000000088000000000000000800000000000040800010000000000080002900004080000880c8001000200808422800000080042300e080810088002840840000000010000000001000105820000000a00000004000801000020140000180040050820408028404202,
     none⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem range5Dense4_valid : range5Dense4.all (validBase 8000001 13000000 1207) = true := by
  decide +kernel

private def range5Dense : List Base := range5Dense1 ++ range5Dense2 ++ range5Dense3 ++ range5Dense4

private theorem range5Dense_valid : range5Dense.all (validBase 8000001 13000000 1207) = true := by
  simp [range5Dense, range5Dense1_valid, range5Dense2_valid, range5Dense3_valid, range5Dense4_valid]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def range5Tail1 : List Base :=
  [⟨[(7, 1), (3, 2), (2, 5)], .all, none⟩,
   ⟨[(17, 1), (5, 1), (3, 1), (2, 3)], .all, none⟩,
   ⟨[(7, 1), (5, 2), (3, 1), (2, 2)], .all, none⟩,
   ⟨[(5, 1), (3, 3), (2, 4)], .all, none⟩,
   ⟨[(13, 1), (7, 1), (3, 1), (2, 3)], .all, none⟩,
   ⟨[(37, 1), (5, 1), (3, 1), (2, 2)], .all, none⟩,
   ⟨[(31, 1), (3, 2), (2, 3)], .all, none⟩,
   ⟨[(7, 1), (5, 1), (2, 6)], .all, none⟩,
   ⟨[(7, 1), (3, 4), (2, 2)], .all, none⟩,
   ⟨[(19, 1), (5, 1), (3, 1), (2, 3)], .all, none⟩,
   ⟨[(13, 1), (5, 1), (3, 2), (2, 2)], .all, none⟩,
   ⟨[(7, 2), (3, 1), (2, 4)], .all, none⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem range5Tail1_valid : range5Tail1.all (validBase 8000001 13000000 1207) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def range5Tail2 : List Base :=
  [⟨[(17, 1), (7, 1), (5, 1), (2, 2)], .all, none⟩,
   ⟨[(5, 2), (3, 1), (2, 5)], .all, none⟩,
   ⟨[(67, 1), (3, 2), (2, 2)], .all, none⟩,
   ⟨[(31, 1), (13, 1), (3, 1), (2, 1)], .all, none⟩,
   ⟨[(29, 1), (7, 1), (3, 1), (2, 2)], .all, none⟩,
   ⟨[(41, 1), (5, 1), (3, 1), (2, 2)], .all, none⟩,
   ⟨[(59, 1), (7, 1), (3, 1), (2, 1)], .all, none⟩,
   ⟨[(31, 1), (5, 1), (2, 4)], .all, none⟩,
   ⟨[(13, 1), (3, 1), (2, 6)], .all, none⟩,
   ⟨[(5, 4), (2, 2)], .all, none⟩,
   ⟨[(13, 1), (7, 2), (2, 2)], .all, none⟩,
   ⟨[(71, 1), (3, 2), (2, 2)], .all, none⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem range5Tail2_valid : range5Tail2.all (validBase 8000001 13000000 1207) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def range5Tail3 : List Base :=
  [⟨[(61, 1), (7, 1), (3, 1), (2, 1)], .all, none⟩,
   ⟨[(3, 4), (2, 5)], .all, none⟩,
   ⟨[(13, 1), (5, 2), (2, 3)], .all, none⟩,
   ⟨[(31, 1), (7, 1), (3, 1), (2, 2)], .all, none⟩,
   ⟨[(47, 1), (7, 1), (2, 3)], .all, none⟩,
   ⟨[(11, 1), (5, 1), (3, 1), (2, 4)], .all, none⟩,
   ⟨[(17, 1), (13, 1), (3, 1), (2, 2)], .all, none⟩,
   ⟨[(7, 1), (3, 1), (2, 7)], .all, none⟩,
   ⟨[(41, 1), (11, 1), (3, 1), (2, 1)], .all, none⟩,
   ⟨[(17, 1), (5, 1), (2, 5)], .all, none⟩,
   ⟨[(29, 1), (3, 1), (2, 5)], .all, none⟩,
   ⟨[(67, 1), (7, 1), (3, 1), (2, 1)], .all, none⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem range5Tail3_valid : range5Tail3.all (validBase 8000001 13000000 1207) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def range5Tail4 : List Base :=
  [⟨[(59, 1), (3, 1), (2, 4)], .all, none⟩,
   ⟨[(43, 1), (11, 1), (3, 1), (2, 1)], .all, none⟩,
   ⟨[(71, 1), (5, 1), (2, 3)], .all, none⟩,
   ⟨[(13, 1), (11, 1), (5, 1), (2, 2)], .all, none⟩,
   ⟨[(11, 2), (3, 1), (2, 3)], .all, none⟩,
   ⟨[(13, 1), (7, 1), (2, 5)], .all, none⟩,
   ⟨[(73, 1), (5, 1), (2, 3)], .all, none⟩,
   ⟨[(61, 1), (3, 1), (2, 4)], .all, none⟩,
   ⟨[(37, 1), (5, 1), (2, 4)], .all, none⟩,
   ⟨[(19, 1), (13, 1), (3, 1), (2, 2)], .all, none⟩,
   ⟨[(31, 1), (3, 1), (2, 5)], .all, none⟩,
   ⟨[(23, 1), (11, 1), (3, 1), (2, 2)], .all, none⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem range5Tail4_valid : range5Tail4.all (validBase 8000001 13000000 1207) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def range5Tail5 : List Base :=
  [⟨[(19, 1), (5, 1), (2, 5)], .all, none⟩,
   ⟨[(3, 1), (2, 10)], .all, none⟩,
   ⟨[(11, 1), (7, 1), (5, 1), (2, 3)], .all, none⟩,
   ⟨[(47, 1), (11, 1), (3, 1), (2, 1)], .all, none⟩,
   ⟨[(7, 2), (2, 6)], .all, none⟩,
   ⟨[(79, 1), (5, 1), (2, 3)], .all, none⟩,
   ⟨[(5, 2), (2, 7)], .all, none⟩,
   ⟨[(67, 1), (3, 1), (2, 4)], .all, none⟩,
   ⟨[(29, 1), (7, 1), (2, 4)], .all, none⟩,
   ⟨[(17, 1), (3, 1), (2, 6)], .all, none⟩,
   ⟨[(41, 1), (5, 1), (2, 4)], .all, none⟩,
   ⟨[(59, 1), (7, 1), (2, 3)], .all, none⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem range5Tail5_valid : range5Tail5.all (validBase 8000001 13000000 1207) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def range5Tail6 : List Base :=
  [⟨[(83, 1), (5, 1), (2, 3)], .all, none⟩,
   ⟨[(17, 1), (7, 2), (2, 2)], .all, none⟩,
   ⟨[(11, 2), (7, 1), (2, 2)], .all, none⟩,
   ⟨[(71, 1), (3, 1), (2, 4)], .all, none⟩,
   ⟨[(61, 1), (7, 1), (2, 3)], .all, none⟩,
   ⟨[(31, 1), (7, 1), (2, 4)], .all, none⟩,
   ⟨[(83, 1), (7, 1), (3, 1), (2, 1)], .all, none⟩,
   ⟨[(11, 1), (5, 1), (2, 6)], .all, none⟩,
   ⟨[(7, 1), (2, 9)], .all, none⟩,
   ⟨[(19, 1), (3, 1), (2, 6)], .all, none⟩,
   ⟨[(67, 1), (7, 1), (2, 3)], .all, none⟩,
   ⟨[(17, 1), (7, 1), (2, 5)], .all, none⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem range5Tail6_valid : range5Tail6.all (validBase 8000001 13000000 1207) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def range5Tail7 : List Base :=
  [⟨[(37, 1), (13, 1), (2, 3)], .all, none⟩,
   ⟨[(19, 1), (13, 1), (2, 4)], .all, none⟩,
   ⟨[(71, 1), (7, 1), (2, 3)], .all, none⟩,
   ⟨[(23, 1), (11, 1), (2, 4)], .all, none⟩,
   ⟨[(47, 1), (11, 1), (2, 3)], .all, none⟩,
   ⟨[(41, 1), (13, 1), (2, 3)], .all, none⟩,
   ⟨[(67, 1), (2, 6)], .all, none⟩,
   ⟨[(17, 1), (2, 8)], .all, none⟩,
   ⟨[(43, 1), (13, 1), (2, 3)], .all, none⟩,
   ⟨[(71, 1), (2, 6)], .all, none⟩,
   ⟨[(13, 1), (11, 1), (2, 5)], .all, none⟩,
   ⟨[(17, 2), (2, 4)], .all, none⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem range5Tail7_valid : range5Tail7.all (validBase 8000001 13000000 1207) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def range5Tail8 : List Base :=
  [⟨[(53, 1), (11, 1), (2, 3)], .all, none⟩,
   ⟨[(73, 1), (2, 6)], .all, none⟩,
   ⟨[(37, 1), (2, 7)], .all, none⟩,
   ⟨[(19, 1), (2, 8)], .all, none⟩,
   ⟨[(47, 1), (13, 1), (2, 3)], .all, none⟩,
   ⟨[(79, 1), (2, 6)], .all, none⟩,
   ⟨[(19, 1), (17, 1), (2, 4)], .all, none⟩,
   ⟨[(59, 1), (11, 1), (2, 3)], .all, none⟩,
   ⟨[(83, 1), (2, 6)], .all, none⟩,
   ⟨[(61, 1), (11, 1), (2, 3)], .all, none⟩,
   ⟨[(89, 1), (2, 6)], .all, none⟩,
   ⟨[(19, 2), (2, 4)], .all, none⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem range5Tail8_valid : range5Tail8.all (validBase 8000001 13000000 1207) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def range5Tail9 : List Base :=
  [⟨[(67, 1), (11, 1), (2, 3)], .all, none⟩,
   ⟨[(97, 1), (2, 6)], .all, none⟩,
   ⟨[(71, 1), (11, 1), (2, 3)], .all, none⟩,
   ⟨[(101, 1), (2, 6)], .all, none⟩,
   ⟨[(103, 1), (2, 6)], .all, none⟩,
   ⟨[(113, 1), (2, 6)], .all, none⟩,
   ⟨[(83, 1), (11, 1), (2, 3)], .all, none⟩,
   ⟨[(127, 1), (2, 6)], .all, none⟩,
   ⟨[(23, 2), (2, 4)], .all, none⟩,
   ⟨[(101, 1), (11, 1), (2, 3)], .all, none⟩,
   ⟨[(103, 1), (11, 1), (2, 3)], .all, none⟩,
   ⟨[(137, 1), (11, 1), (2, 3)], .all, none⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem range5Tail9_valid : range5Tail9.all (validBase 8000001 13000000 1207) = true := by
  decide +kernel

private def range5Tail : List Base := range5Tail1 ++ range5Tail2 ++ range5Tail3 ++ range5Tail4 ++ range5Tail5 ++ range5Tail6 ++ range5Tail7 ++ range5Tail8 ++ range5Tail9

private theorem range5Tail_valid : range5Tail.all (validBase 8000001 13000000 1207) = true := by
  simp [range5Tail, range5Tail1_valid, range5Tail2_valid, range5Tail3_valid, range5Tail4_valid, range5Tail5_valid, range5Tail6_valid, range5Tail7_valid, range5Tail8_valid, range5Tail9_valid]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def range5Sparse1 : List SparseBlock :=
  [(0, [2256549002, 7278457044, 8788435732, 10251108417, 11878421026, 15800197402, 15894634669]),
   (16384, [4197536736, 9313592310, 9488891983, 9960538163, 11470717640, 12165928005]),
   (32768, [2158084710, 8682529009, 9028481093, 15571615942]),
   (49152, [7162897191, 8175006377, 8201077156, 9333457463, 12498108479]),
   (65536, [5043970246, 5402608001, 6302172245, 6988910796, 14439989600]),
   (81920, [1186247304, 4071719887, 4945252354, 10450276830, 13188039295, 13766001681, 13907505931, 15593681424]),
   (98304, [1365454902, 3031520195, 3399598453, 5907841285, 7143141385, 8454828984, 14137033421, 17178038846]),
   (114688, [8391918696, 14122529058, 14931862266]),
   (131072, [5102584613, 7126262009, 7860183609, 8720126178, 11944420288, 12573729456, 16505934151]),
   (147456, [395633375, 933581525, 4327686267, 13560439010, 14341514119]),
   (163840, [721769434, 2882621895, 3519066265, 6661735180, 9382789294, 12219392503]),
   (180224, [3605225694, 5455016133, 9226773312, 10262553395]),
   (196608, [4973536432, 9517953572, 10852938622]),
   (212992, [136488054, 9908158527, 13814235566, 15182447083]),
   (229376, [4715794988, 13784752470]),
   (245760, [3934344210, 8196853887, 10840318501]),
   (262144, [10309813162, 12471894493, 16451343164]),
   (278528, [831685484, 5049062176, 8203035483, 12649300480]),
   (294912, [3377758743, 9490826248]),
   (311296, [626001047, 2904785829, 7143039513, 9224438420, 10864460319]),
   (327680, [3825434689, 4737557622, 10283471955, 12419420554, 14520770938, 15590548233]),
   (344064, [301265147, 5089927246, 5596390111, 12899902622]),
   (376832, [245534918, 4109500719, 6172226046, 12554687487, 15320891416]),
   (393216, [949272620, 4755522315, 6941868482]),
   (409600, [7441002609, 15509783600]),
   (425984, [2162348806, 3234119977, 10548793698, 11395937353]),
   (442368, [503469118, 1562702070, 4802568745, 7275136182, 7998628762, 16707060351]),
   (458752, [2690888333, 4855042190, 7868821633, 10474373828, 12794753589]),
   (475136, [143655100, 2302869746, 2862904390, 11840770738, 14785036786, 15458222558]),
   (491520, [2585952901, 2871320886, 7951724960, 11787219292, 14693757588]),
   (507904, [1543668666, 1699897572, 12886381359]),
   (524288, [387097743, 3004412284, 4243694059, 9235973169, 12850611083]),
   (540672, [1524871870, 4801455144, 9370382833, 9810829826, 10257257358]),
   (557056, [760418532, 7362207831, 9086235039, 9212080911, 13914858590, 15809511775]),
   (573440, [3521135726, 8767456044, 16107258351]),
   (589824, [817095107, 13450391720, 15369311180]),
   (606208, [784646921, 3647295950, 3673432451, 4289061077, 6726845531, 11351003516, 16976593022]),
   (622592, [1956983349, 14055227730, 16468041935]),
   (638976, [883143190, 1150604188, 7465943194, 10021408791, 13890699264]),
   (655360, [3216258056, 3666129521, 3783426378, 8784000063, 12835734143, 14306784217]),
   (671744, [5502227328, 12674228979, 14086837318]),
   (688128, [3585159315, 6583173870, 8656351547, 10383028702, 10609832301, 12937585405]),
   (704512, [2253652516, 3534795283, 8372940923]),
   (720896, [10152395766, 12200313135, 15530537267, 16457457707, 17097351503]),
   (737280, [1172660606, 2009379426, 4054115366, 7063233617, 8502186105, 9789670234, 15677375040, 15863088010]),
   (753664, [2244030649, 10710331533, 12713255906, 13200765156, 16912822319]),
   (770048, [3381772892, 6121701517, 11088806352, 11749384999]),
   (786432, [106021159, 719642718, 8618362003]),
   (802816, [4446175386, 10822440039, 12084920887, 16223875706]),
   (819200, [2601837391, 6231802971, 7962133500, 11593281626]),
   (835584, [2274512920, 7622243279, 12161462334, 12729848313, 16171549374]),
   (851968, [2813628755, 3873546302, 5327074097, 12357833855]),
   (868352, [1233490417, 6826316933, 7430378461, 10956866319, 11690722132, 12615606272, 14791512533]),
   (884736, [452108555, 1987166539, 3072647222, 6470079253, 11704525717, 13138748438, 15161532899, 16218645267]),
   (901120, [1429438616, 7934652603, 11055404032, 12927165226, 13286523771, 13653721300, 16560415100]),
   (917504, [2505236951, 4348584803, 5228278886, 6131348176]),
   (933888, [6677664890, 7156675451, 9439310645, 10584507070, 11497775716]),
   (950272, [4759531795, 5375226381, 8252428670, 11669750207, 14906618702]),
   (966656, [9261367962, 13508055429]),
   (983040, [632492275, 808599939, 2284023862, 6310412822, 6989873245, 15312688083]),
   (999424, [1155854749, 7161021303, 13686145333]),
   (1015808, [7455491117]),
   (1032192, [14775567443, 16718750410]),
   (1048576, [3738288836, 4726227400, 9353412714, 12945879197, 14861554164, 15830701151, 16579122344]),
   (1064960, [4999741845, 6090342625, 12238078219, 14263862328, 16433439057, 16594927958]),
   (1081344, [2368864676, 5533380743, 7373738557, 9654464971, 12277908119, 15082958913, 15093342805]),
   (1097728, [2373189851, 6619775212, 12461364137]),
   (1114112, [693273476, 2096185563, 5750711161, 7223792243, 9664024890, 14134075531, 15811625488]),
   (1130496, [5454709270, 10493424208, 12289552458]),
   (1146880, [8988443186, 12518220773, 14463172812, 16539354183]),
   (1163264, [6870532497, 7631782030, 15282212894]),
   (1179648, [1175532399, 8231576478, 9411302363, 15115386880]),
   (1196032, [7419822089, 7639057156, 8183329113, 8409740266, 11860710043, 12521161735, 14088712834]),
   (1212416, [2129814171, 5374083384, 5481038271]),
   (1228800, [1075979350, 3652473672, 4221698762, 16964170230]),
   (1245184, [3610366264, 4722901994, 4804882541, 9035911292, 10348528447]),
   (1261568, [3341889859, 4007792861, 5505393701, 8570028839, 9258095239, 12838031603]),
   (1277952, [1273279549, 5357322660, 5519819825, 8411014103, 8877376565, 9222303891, 10135761733, 12841063246, 15727915344]),
   (1294336, [8164385285, 9919807945, 14984266213]),
   (1310720, [585462365]),
   (1327104, [3837039763, 14504235217, 15143699461]),
   (1343488, [1508176126, 8434918393, 9010766508, 15204647362, 15894454509, 16486785715]),
   (1359872, [2903851231, 12105003521]),
   (1376256, [7162028526, 9813708811]),
   (1392640, [7529972039, 8652145427, 11830055494, 13094728025, 16161841380, 16726963073]),
   (1409024, [1769075051, 4696879259, 10158613242, 10815267350, 11941261849, 13677867234]),
   (1425408, [6803423521, 9529516385, 11029074190, 15580910120]),
   (1441792, [529608956, 9158673534, 11162226775, 11450491377, 13027758177, 15525565549]),
   (1458176, [1098166475, 5832536166, 8217891668, 8642445573, 12888076995]),
   (1474560, [7215583372, 10203935128, 11716817421, 15517139406]),
   (1490944, [664913078, 13502743412, 15299826555]),
   (1507328, [4344595040, 10374767549, 12404671166, 16557155294]),
   (1523712, [782352741, 4708221077, 7077151607, 7548867003, 15090139664, 16184087285, 17127555550]),
   (1540096, [545583466, 6016070047, 10671620511, 11455815695, 13864387101, 14748577999]),
   (1556480, [2586042909, 5848126092, 10827977086, 11364466830, 15694209771]),
   (1572864, [1150612028, 14354145628, 16503563187]),
   (1589248, [3867488625, 15991165910]),
   (1605632, [2851160571, 4193562843, 6046179605, 13578055767]),
   (1622016, [9846281110, 11005940714, 17102442638]),
   (1638400, [6840180787, 12408091228]),
   (1654784, [2466505513, 11190534165, 11538760258, 12021051953]),
   (1671168, [16439775934]),
   (1687552, [2706616343, 3842294241]),
   (1703936, [888225888, 4257280858, 4291138585, 10155611075, 15594562289]),
   (1720320, [5406712482, 11710796154, 11871982630, 12808441859, 16993268285]),
   (1736704, [3467948072, 7396967294, 13565542652, 13949403563, 15030345966]),
   (1753088, [3948196695, 4210078011, 15157211856]),
   (1769472, [2110837927, 2720351173, 3535098664, 6988787839, 7247028539, 9546560282, 15168852265, 16678814278]),
   (1785856, [7473378123, 14346662710, 16368571189]),
   (1802240, [887308957, 929214830, 1931633077, 1951445892, 4847882288, 9847308723, 12696413002]),
   (1818624, [6524404558, 14488485903]),
   (1835008, [7366373868, 11511587941, 13315077254, 15286395309]),
   (1851392, [8796586884, 12026437876, 16398934576]),
   (1867776, [500335780, 7835201706, 11603701877, 12142711330]),
   (1884160, [4956672747, 8612037463, 12232827702, 12497011486, 16938045727]),
   (1900544, [1283670890, 4961923174, 6710256587, 11208560844, 13963977604]),
   (1916928, [1902289373, 8200183938, 12635664502]),
   (1933312, [4088529676, 8431841551, 11640594663]),
   (1949696, [117605057, 2873250386, 9641886216, 11472557159]),
   (1966080, [1282716523, 13344276846, 14627689021]),
   (1982464, [6526485050, 10989154913, 14726521058]),
   (1998848, [6263529687, 8509513752, 9232990455, 14316421335]),
   (2015232, [572699062, 3443859657, 5781979169, 7533138202, 8206487749, 11419063334, 13129613356, 14542762203]),
   (2031616, [9620951280, 16352797243]),
   (2048000, [2441397393, 4342411540, 7634936188, 12218163337]),
   (2064384, [12915552279, 16262620335]),
   (2080768, [4037280166, 5956231649, 7684190778, 15028270137, 15087989028]),
   (2097152, [7632646456, 9978418050]),
   (2113536, [15419662543, 16394785848]),
   (2129920, [1162064546, 1347449988, 12898795879, 15076566069, 16256221760]),
   (2146304, [4869939218, 14546101010]),
   (2162688, [943866153, 3434397955, 5274645581, 12308509077, 15721611471]),
   (2179072, [4305551474, 4723192138, 5072049327]),
   (2195456, [16779482021]),
   (2211840, [3295765080, 3589321115, 4302644016, 5212602611, 9565245477]),
   (2228224, [3807458011, 15890351013]),
   (2244608, [4690719311, 9101787985, 15118713061, 16104161349]),
   (2260992, [3428897485, 6156251139, 7140008239, 12040876115]),
   (2277376, [2779026325, 6507545725, 10013991693, 10933650611, 13292937924, 13631603082, 14761124263, 16646370072]),
   (2293760, [11107913775, 11479958674]),
   (2310144, [2392965493, 8558731406, 9466557618, 11022762782, 15960453956]),
   (2326528, [696493194, 5059703580, 5830377889, 9535885389, 12817055915]),
   (2342912, [2589299831, 9720456125, 13794095171]),
   (2359296, [445993724, 12667117793, 14636110334, 15225434457]),
   (2375680, [4238561862, 5770661888, 6051496248, 11011392308, 11946566511, 12181504687, 12376649736, 12748632670, 16007606902]),
   (2392064, [877957380, 1340236238, 2781143897, 2819719723, 8689807456, 12790617166]),
   (2408448, [199229501, 5101654383, 7014002895, 7548854944, 9222565928, 15800111897]),
   (2424832, [15667106772, 16786883199]),
   (2441216, [1195741682, 3885293788, 5250613872, 9192964483, 10658906823, 10815041909, 12829479779]),
   (2457600, [6067417877, 8672903420, 8762978551, 15818986077]),
   (2473984, [4172398963, 4631872060, 9140548412]),
   (2490368, [3967087307, 8839611038, 11139330176, 11916198930, 14071972857]),
   (2523136, [897716746, 4991385969, 11933024466, 15715210323]),
   (2539520, [6357606971, 10567697053, 11079599134, 12256133649, 13291896946, 15326101562]),
   (2555904, [1764037750, 2814657305, 8267055929, 9910105160]),
   (2572288, [517227188, 1675777017, 8454742403, 9998287899]),
   (2588672, [1079361924, 5147533531, 7119851997]),
   (2605056, [2073183135, 10486837775, 11437233267, 11499975099, 12321136782, 13780717805]),
   (2621440, [108094355, 992232581, 4978684345, 8019858241, 8554512798, 14849196636]),
   (2637824, [909329155, 1324458411, 6452069119, 8202113729, 10786955728, 13691433260]),
   (2654208, [5759992708, 6605136344, 8624779679, 12132430902, 16263565570, 17064681894]),
   (2670592, [5966434901, 6122959200, 6906233477, 15141609514]),
   (2686976, [9984864645, 13140836553]),
   (2703360, [2119524548, 4662100133, 8590140234, 9188000725, 14296364037, 14571094865]),
   (2719744, [617923207, 694289566, 2169667764, 2750529755, 2783060670, 3160584429, 9158550381, 10257347310]),
   (2736128, [1523662983, 10381116537, 15288615369]),
   (2752512, [1068666931, 5483151540, 8149688834, 14702428884]),
   (2768896, [2883716245, 9775125510, 12851565386, 13093888368, 13151404701, 15935353996]),
   (2785280, [3206697533, 4423107302, 7159791842, 10475360294, 11526025978, 16909463870]),
   (2801664, [408245252, 2625954922, 2866832445, 7782679422, 14186479772]),
   (2818048, [587333818, 1957847368, 2097316641, 3134272340]),
   (2834432, [2903818319, 5978062911, 9142681819, 12309349459]),
   (2850816, [4771344622, 5784023577, 6042148894, 11059581032]),
   (2867200, [3372277921, 4122206392, 13811048555]),
   (2883584, [3718279846, 7071904689, 8896385033, 15732966045, 16014979484]),
   (2899968, [4799419556, 10333868452]),
   (2916352, [5191820011, 5767324345, 7753302037, 11124687356]),
   (2932736, [3381994015, 4940993681, 9114284062, 9151221995, 9198416297, 13819261971]),
   (2949120, [7005618332, 13286802048]),
   (2965504, [904151357, 4826768232, 8542896227, 10551976203, 13796246419]),
   (2981888, [307866, 7109624601, 12974129707, 14023684798]),
   (2998272, [974447407])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem range5Sparse1_valid :
    range5Sparse1.all (sparseValid 8000001 0 range5Tail) = true := by
  decide +kernel

private def range5Extra1 : List Exception := []

private theorem range5Extra1_valid : range5Extra1.all (validException 8000001) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem range5Covered1 :
    Covered 8000001 0 3000000 1207 range5Dense range5Sparse1 range5Extra1 := by
  unfold Covered
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def range5Sparse2 : List SparseBlock :=
  [(0, [5944484180, 7505854701, 9832715327, 12185670404, 13025584221]),
   (16384, [467674261, 4930520157, 6248772203, 8151897053, 12710883349, 13934658379]),
   (32768, [7298303073, 13982875867, 14935994930]),
   (49152, [74756304, 14322700360, 14403552433]),
   (65536, [3059004119, 5122409591, 7885456026, 10320130678]),
   (81920, [6376698639, 7115878901]),
   (98304, [1572111507, 2361561090, 16115646908]),
   (114688, [3156525990, 8683344076]),
   (131072, [4572921983, 8012337756, 9001141226, 16427388982]),
   (147456, [9266590724, 11597505025, 16872911475]),
   (163840, [4082237479, 6069465273, 16227926946, 16888505397]),
   (180224, [2054459563, 2309288597, 3410293449, 11250303168, 12800135968, 16225984822]),
   (196608, [140587725, 5982457916, 12031496709]),
   (212992, [2968666976, 12200317400]),
   (229376, [1872020223, 2348912890, 3329369072, 3706777879, 7691628720]),
   (245760, [2786144463, 16445125528]),
   (262144, [5226364986, 6689120259, 6912594202, 13419688573, 16561226550]),
   (278528, [1198818464, 9814967409, 13310009671]),
   (294912, [3249619955, 6878687809, 8901686207, 15441638157]),
   (311296, [5327107217, 5667718023, 10056020622, 17050972452]),
   (327680, [6276907353, 9015772142, 9789793105, 12759163817, 14413988325, 15873675478]),
   (344064, [7215386927, 12330516795, 15224554384, 15979556875]),
   (360448, [209798122, 7658877770, 11197018382, 12848549972, 13629435949, 16368604245]),
   (376832, [4172366163, 8814694509, 12353536247]),
   (393216, [3434405992, 6737478815, 13506863756]),
   (409600, [2481004814, 6623171394, 7278297511, 11191616079, 11715854871, 15448764639]),
   (425984, [3347419530, 4398093014]),
   (442368, [2153947438, 4126486715, 10952688759]),
   (458752, [13358162168, 16558211168]),
   (475136, [3798090478, 4435894974, 4589937564, 9919677010, 10614031078, 11781046819, 12252935108, 14609068569]),
   (491520, [469763009, 2897379448, 3808666682, 5181272820, 8586875975, 9099898926]),
   (507904, [450917341, 3786412515, 8508277537, 11628032476]),
   (524288, [13671687005, 15732093363]),
   (540672, [1380221234, 7423111611, 12975403501, 14369833674, 15900885666]),
   (557056, [4065558679, 8104530111, 8674050785, 10844693645, 10873794665, 16787903430]),
   (573440, [11803095178]),
   (589824, [2576433308, 2912010828, 4974445482, 10248921694]),
   (606208, [1995785280, 9929044660, 11060405353, 12870459749]),
   (622592, [1667416846, 3979433088, 4271989854, 5572334501, 6210786216, 8792556652, 9962922084, 12702703942]),
   (638976, [1129333879, 2081850511, 3630310285, 8656343227, 8687775847, 9999307954, 12578890585, 14417945694]),
   (655360, [6834757710, 7636824547, 12213978234, 15962837008]),
   (671744, [2604876914, 6125921078, 11407541307, 11777925313]),
   (688128, [1373901117, 5667815559, 7539524174, 8052150779, 11128652100, 11317576188, 11506332679, 12661687283]),
   (704512, [9211913359, 11939315910, 12779073576, 14941225116, 15607313074]),
   (720896, [1155678685, 12011614400, 13710262500, 14860632930, 15568461987]),
   (737280, [4286792330, 8021684982, 11584979889]),
   (753664, [9806496490]),
   (770048, [1708303063, 5278687509, 5484229310, 7172571194, 7568928918, 7749059454, 8509436403, 11151848280, 15493029931, 15665841145]),
   (786432, [2732679398]),
   (802816, [1222709710, 3874619560, 7950557389, 9715364012]),
   (819200, [8298545350, 8421470971]),
   (835584, [1933951218, 6356680797, 10034078391, 10524865367, 11585880127, 14221087622, 16171352638]),
   (851968, [6878806874, 15789801622, 15880798719, 16003453126, 16135795586]),
   (868352, [3894731542, 8714916011, 11000930739, 12212060621, 14445397025, 14867959811]),
   (884736, [4558299784, 8417280483, 10917986882, 13088682774]),
   (901120, [1023730842, 4166300740]),
   (917504, [2173727772, 3517091989, 5402394810, 8770598018, 14033179176]),
   (933888, [2050265496, 4727288345, 8753754226, 16064488154]),
   (950272, [2825961579, 10558407092]),
   (966656, [8075219556, 8862638698, 13426054298]),
   (983040, [5230633442, 5413945704, 11205145074]),
   (999424, [790945925, 1622372595, 3323257647, 4033986939, 4842402854, 8571237150, 10049778465, 14452678763, 16160977138]),
   (1015808, [377865386, 3322282394, 4070744885, 9440641219, 15187735210]),
   (1032192, [3448849055, 4520575984, 5656158853, 11780051670, 14277665225]),
   (1048576, [2124550406, 7006847573, 7035990382, 8878547779]),
   (1064960, [944898747, 3552641033, 6376723532, 8337391643, 11164217451, 13826670853]),
   (1081344, [6982808131, 9014947863, 9688101579, 11704295694, 12994319249, 14293218171, 14815498319]),
   (1097728, [7343293528, 9647047073, 10905379329, 14559810708, 17026929297]),
   (1114112, [3602019176, 9708827236, 16663265859]),
   (1130496, [6574670106, 7772213385, 13343220895, 14696116480]),
   (1146880, [265405111, 275907592, 4468212068, 5207470573, 9218351723, 13456421260, 15488659927]),
   (1163264, [3570488311, 4555268154, 8081740915, 14829274078]),
   (1179648, [1283527058, 2169533143, 11009171683, 16756588825]),
   (1196032, [1272009135, 4292953150, 4295279578, 12597744105, 12766491611]),
   (1212416, [3520377876, 7807784069, 8913044050, 12595708482, 16197719147, 16924328178]),
   (1228800, [6042075798, 16476640431]),
   (1245184, [1256350013, 3336650974, 5229621864, 9250583086, 12068373447, 13840303232, 14773478183]),
   (1261568, [2111116372, 7443141205, 7476404390, 8874419163, 9332327145, 10221671558, 15486574799]),
   (1277952, [908308757, 3893535231, 4488065306]),
   (1294336, [3387040830, 10942198328, 11712958693, 13922075284, 14701343474]),
   (1310720, [15386162220, 15541138572]),
   (1327104, [4780782299, 5340578839, 12988887256, 15184482895]),
   (1359872, [4127310250, 6565429431, 12225409279, 15745594346]),
   (1376256, [13466144949]),
   (1392640, [1862304178, 3266392232, 4360004125, 6943757390, 10593955963]),
   (1409024, [10105275172, 11699274404, 14756688319]),
   (1425408, [36791160, 6186942937, 11314364621, 11537781192, 12932169908, 13387256176, 16099107420]),
   (1441792, [48554973, 2017628498, 5978144823, 11671913352, 11712730070]),
   (1458176, [2435126213, 2684544065, 2784236635, 4152668529, 13841514689]),
   (1474560, [2944549233, 4520522187, 7960867793, 7983195284]),
   (1490944, [1344389430, 1848787160, 2817700032, 3285324308, 13887505170]),
   (1507328, [333828622, 1654977414, 3193287060, 4797351024, 9951031734, 15298900670, 15945781251, 16038052155, 16197383275]),
   (1523712, [6238110743, 11478032918, 12000198713, 15738094492, 15944860846]),
   (1540096, [3827368197, 7950615629, 11159266166, 12458210047, 12773905542]),
   (1556480, [223462516, 2104579160, 2718044602, 15489643538]),
   (1572864, [166871328, 889413914, 4365378168, 7313010718, 12010455070]),
   (1589248, [2357510161, 7275221286, 13521698843, 14956147280, 15881015615]),
   (1605632, [383894078, 4929708647, 8471725147, 12325204677, 16126111771, 16477623062, 16783589709]),
   (1622016, [369124266, 928191127, 11012452845, 13061181962, 14677172527]),
   (1654784, [12194029748, 14160052353, 14742004183, 15879877457]),
   (1671168, [207782509, 1025708869, 1782874633, 4173644153, 8171847839, 10389520466, 13959807279, 15529722613]),
   (1687552, [1671754726, 11394904344]),
   (1703936, [4042539360, 8605688400, 9921794190, 12158534040, 12834894618, 13646255006, 14813598240, 15058817071, 15197098068, 16871752550]),
   (1720320, [3500483509, 8819880755, 15677554955]),
   (1736704, [7636042149, 15733142530]),
   (1753088, [3023356419, 10569887809, 13112524959, 13897904430]),
   (1769472, [3155305612, 8143470797]),
   (1785856, [5081478142, 5604803292, 11819897962, 16992191556]),
   (1802240, [538185996, 1003704647, 5286011087, 6041071919, 6068245427, 7154585615, 15181525757, 16946381551]),
   (1818624, [4654948688, 5236936997, 11688849539, 12333441757, 12629373058]),
   (1835008, [5843731239, 9495163872, 12864225970, 14273302834]),
   (1851392, [1677094971, 1834074311, 2870006444, 3765809195]),
   (1867776, [2238922859, 7803732854, 7901377563, 12484506637, 15634367565]),
   (1884160, [6620017343, 9514107087, 13905334855]),
   (1900544, [1324380187, 6377550022, 8396226891, 9743385737, 10673570019]),
   (1916928, [1713402213, 6951170300, 8737997511, 9644941534, 11676205403, 15571419262, 16232002289, 16583491803]),
   (1933312, [419537338, 1904566858, 2893161291, 5729751409, 7786938533]),
   (1949696, [314880665, 749863695, 2714842164, 3750903868, 6081905162, 8493719778, 10760511837, 12812628339, 12941767533]),
   (1966080, [433434791, 16130413008]),
   (1982464, [7580287639, 10511188362, 10715717672, 12789563767]),
   (1998848, [1162023689])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem range5Sparse2_valid :
    range5Sparse2.all (sparseValid 8000001 3000000 range5Tail) = true := by
  decide +kernel

private def range5Extra2 : List Exception := []

private theorem range5Extra2_valid : range5Extra2.all (validException 8000001) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem range5Covered2 :
    Covered 8000001 3000000 2000000 1207 range5Dense range5Sparse2 range5Extra2 := by
  unfold Covered
  decide +kernel

private theorem range5Represents (n : ℕ) (hlo : 8000001 ≤ n) (hhi : n ≤ 13000000) : Represents n := by
  by_cases h1 : n < 11000001
  · exact block_sound range5Dense_valid range5Tail_valid
      range5Sparse1_valid range5Extra1_valid range5Covered1 n (by omega) (by omega) hhi
  exact block_sound range5Dense_valid range5Tail_valid
      range5Sparse2_valid range5Extra2_valid range5Covered2 n (by omega) (by omega) hhi

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def range6Dense1 : List Base :=
  [⟨[(11, 2), (3, 1), (2, 3)], .all,
     none⟩,
   ⟨[(11, 2), (7, 1), (2, 2)], .all,
     none⟩,
   ⟨[(29, 1), (2, 7)], .all,
     none⟩,
   ⟨[(19, 1), (11, 1), (2, 4)], .all,
     none⟩,
   ⟨[(37, 1), (11, 1), (2, 3)], .all,
     none⟩,
   ⟨[(5, 2), (2, 7)], .all,
     none⟩,
   ⟨[(11, 2), (2, 5)], .all,
     none⟩,
   ⟨[(61, 1), (2, 6)], .all,
     none⟩,
   ⟨[(31, 1), (2, 7)], .all,
     none⟩,
   ⟨[(41, 1), (11, 1), (2, 3)], .all,
     none⟩,
   ⟨[(43, 1), (11, 1), (2, 3)], .all,
     none⟩,
   ⟨[(59, 1), (2, 6)], .all,
     none⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem range6Dense1_valid : range6Dense1.all (validBase 13000001 22000000 1538) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def range6Dense2 : List Base :=
  [⟨[(23, 1), (11, 1), (2, 4)], .all,
     none⟩,
   ⟨[(53, 1), (2, 6)], .all,
     none⟩,
   ⟨[(13, 1), (2, 8)], .all,
     none⟩,
   ⟨[(47, 1), (11, 1), (2, 3)], .bits 0x4c24404424c4b0620ca0f85e0c20da24d48ad20c2ac02624805a30c014788e386848c460c40cf40ea84c08da4404f40e2890929e821228468ae8062474debe52306a0eaa486e0860da02b096504680ea7ea090ca0e54f26a8028702ea2a0103ca6fc3c42a2ea5242e4902496864c9e92aa16e638da1014be0464d2aa42b2cebcd973fe7bfa2ebb2ece15e7c061d5ada650f9808a355eca8c5c0fe284a7cd82c81b63dd7a37d773fbdd78ba59fe8e187c6656ed5fc6f81a56961cd492e2fd5c57,
     none⟩,
   ⟨[(2, 12)], .bits 0x309fccf4fdd6f11a34e3dfbaaeeb9f7467b98efd9c57fee9adfdfdefb33ff6f75b7fdfffff379d74fffee14f77debebefdbd453d90bdf63a3e6cfd3fb9eff3bf667755e7b7febedfb3e1f6cf4787af906efdf77d3ce622fecebd55f73a7efffc2f6cdfb3f6af6bf377f6cd3524de377eafffafb5e5c87bdf97d7f76ee7f7ae07dedf9ce74a7ff9f636f37b7e,
     none⟩,
   ⟨[(7, 2), (2, 6)], .all,
     none⟩,
   ⟨[(17, 1), (13, 1), (2, 4)], .all,
     none⟩,
   ⟨[(3, 6), (2, 2)], .all,
     none⟩,
   ⟨[(11, 1), (5, 1), (2, 6)], .bits 0x230a4e8280613846749d8160421084615c03c3c46308f23a2f83884211a0b02e4790c52181607496639c460681a908e2708e89426231ceb10a1f86c4e989f2762e0388e23385a4094793ce2769d418bc71084ad4cbb15ee2309f27f0da558c311a4b21f4712c6690ec4fe9c218846cbdc7528661484dfdada75e6a12eaa14e4298d6a3e252bdcce33d5e20f463bd63b0de150a5730efbd6fea5bcff3dcd671fc2588e2d9b4b36d43399fa18affd4ed21d8d236c5a12973fab49519c2758ce908d,
     none⟩,
   ⟨[(67, 1), (2, 6)], .bits 0x37cc0d5011240001b2b4f932c800904894863281802090412460e4931920000037da5120ca44004921de1cea0464900124d112a010a880480124586610a48209232635d6f4210041000899c40ff3980105e6d69a41486b09210430e82013086021ad35a11837144c00b208ee13330724a491e91d79d42d40b404ca58660e80008396d023643411748210c2a05117f3541568c5a76109395e2065422078e1350a32aec31830f9c918102432092031607e67900f8b04b98917a76f271009e203ad6,
     none⟩,
   ⟨[(71, 1), (3, 1), (2, 4)], .bits 0x1040208209001008208209049048208209049048208209009008208209049048208209049008248209041048240201049048248200041048248201049048208240249048248241249048048241249048248241249048048240249049248041249048248241249009248241249009248241241209048241209209248241249209240249249209248249249209040241249249048249209248248048249249048049249201248049249249248249249249249249249241249249241249249249241,
     none⟩,
   ⟨[(17, 1), (2, 8)], .bits 0x1208088201018020401040a80008d21432041001830080b001485090000450bc2c400922009242000140401368680024900012082540012185800680120000e806c50021401dc441400220521028001c85003604482c8890148964a400b68220045f021488404808001a9185243014284d048402400907000e0b02d961608030044c90038ec4023401ae0165442c0c0a9502a4080205400d08209080a610042093418949b00111b12000000384168062050080a40a140d1083222214a0040620,
     none⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem range6Dense2_valid : range6Dense2.all (validBase 13000001 22000000 1538) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def range6Dense3 : List Base :=
  [⟨[(83, 1), (5, 1), (2, 3)], .all,
     none⟩,
   ⟨[(3, 1), (2, 10)], .bits 0x324d34ba4966be5b34d36966d6693cd6eb25d2f966de69edd2696cda69af926d2cd2496fb34b65da4de7b26966da6f2cf36d6ef2696cf66d65b3eb2e97ede6967966924b649a696db26da7fe69e6966964f3eb24f67967926967f64b64f6696ff36d3d92696db24d67b66b2cf26925b36df4fa5f65b24b2db24b65b24964b25965f26f24926ba4f66d25b76d,
     none⟩,
   ⟨[(7, 1), (2, 9)], .bits 0x8142c488142f5aa522c50a94aa4aa11244ca54a058b122944854a448990a25aa512c4a915a158a14234e8d0a04091323469d0214295aa546951a242819334295022649122160d3166e7cd1b5419512061893a24d839244e83020498ba7762d52e344c70334097a3744870a565c78a6eecf024e6d306156b5a685285fa17ceb0ae70ad8fc48e372142f9ea1449bfb47ae177844fd9b862f162768ef165e9c1b3a66c94f0efab53e6491462c0c713346a3c70468d1a15be752464875e4e1b96727,
     none⟩,
   ⟨[(71, 1), (2, 6)], .bits 0xe5c1800580000000100040850f0010006002a0c10098182400084182010500081148100114011660a02282001c00162029a0828084084081604000010d1a520001001003001900206c00900042a90008460a14420008001890000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000122816880a46c81a50100440098882100210960044093000c01000e01242a6181311517002110d1004e0134c11222448085259c0,
     none⟩,
   ⟨[(79, 1), (5, 1), (2, 3)], .all,
     none⟩,
   ⟨[(73, 1), (2, 6)], .bits 0x4045001000012080200000002400008180100800008000012000000000042009a600000008000008000110010020200400440800020000800e000000400440980022008048480001000400100001000000410000000043202420480090000080000000000440000007010820800800200008820000000201000014200000212880050801804000018c420802000000a1a02ac020041009010000220030104110000b04000000080000030108060020008ac20004400000a0000044002000206,
     none⟩,
   ⟨[(37, 1), (13, 1), (2, 3)], .bits 0x1000d022001000409200203008d8005232001002c02220a012485800c02202180ac0ba22e030809a02522202d812c0ba30e0e0405822c2320a50382038326871094032412a00403021793069714b583343121a10282878726931490033431a2a713b287173697a43581b43503a707b2a31606351505a22535820395afae1f06bf3e088aaef773e3ce9e7e4f3627bfbceacf6f36a35fd8064916be17b599aee7d3ffcce9d7aeceb7f99fd7fbef57f7579a5aab5ab30bbbf896e7f7bece33ff377f,
     none⟩,
   ⟨[(17, 1), (3, 1), (2, 6)], .bits 0x1201208208248241241041049048208208209209041041041241208208208249241041041049248208208209249041041241249208208249249041041049249208208209249241041041249248208209249249041041249249208208249249241041249249248209249249049041249249209208249249241241049249248249209249249049241249249209248249249241249249249249249249249049249249249209249249249241249249249249249249249249249249249249249249249,
     none⟩,
   ⟨[(53, 1), (11, 1), (2, 3)], .bits 0x100c80442000104000000000008000000008010420000000a0000000004400001088000140010010000010804018004000000011100030084000080004c00008000000000000000020042800c040000004108000000004000000008090000000044000010001801080000000040000080000001080002424004000400080082080048202000400050422004082020001031000002080140000080000000b00020000000420810400000000000100000000002090001040000420000010500000,
     none⟩,
   ⟨[(19, 1), (13, 1), (2, 4)], .bits 0x4420000000a004080004020c1440048000210208020a040218804022044442884a8208c04209444106080801800000210408184144081060084c46008044100890418e401008c004006583088460080511008a80001802d910c48028060d03800020002000184810c9120100590458655124090b8b4403a89ba8c08e0048127089cf002808d04102d6630881510046221689104058070300972008c571228141428016002ca0230245679da132920da1027,
     none⟩,
   ⟨[(89, 1), (5, 1), (2, 3)], .bits 0x84000c4000c42008400084200c40008420884008842028400084202c4a00c420284a00842028420084200c420084200242008420004200c42084420086210043018521024220842184422184210142008421204262852301c2008521004201842100c20085610142008421434200842102c2018421084a01842109422084210a42a0846108c20486230d621084a108523a86316c471294610a6310862908021096398b221084298803188421bc62128421984211ec2b0c4a939e390a425a84,
     none⟩,
   ⟨[(83, 1), (3, 2), (2, 2)], .all,
     none⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem range6Dense3_valid : range6Dense3.all (validBase 13000001 22000000 1538) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def range6Dense4 : List Base :=
  [⟨[(79, 1), (2, 6)], .bits 0x8402001000000000060000240000040000208160002c000002a0040000002000600008002000000004000000200000000a0200000000400004000000000000002008104000000100002001200400001200080800003800008000000000800000000000102000008000001800000000a00100000000000080000000000000800010000000000105200000020000001000000304000800000020080000040028000000000820c8000000000800000201000000000000040000000000000000400,
     none⟩,
   ⟨[(17, 2), (2, 4)], .bits 0x4002400806000000000000008000010810000000000000000a000000000000000001040020020000400000010001002000003400012000000000108020020002012000800401201022000204018000008000001000040400000000100800100002824120a010500000000080009010000080a0000080080000000000620081000200000220080010421444080800000848026202010084004400000002,
     none⟩,
   ⟨[(41, 1), (5, 1), (2, 4)], .all,
     none⟩,
   ⟨[(59, 1), (7, 1), (2, 3)], .all,
     none⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem range6Dense4_valid : range6Dense4.all (validBase 13000001 22000000 1538) = true := by
  decide +kernel

private def range6Dense : List Base := range6Dense1 ++ range6Dense2 ++ range6Dense3 ++ range6Dense4

private theorem range6Dense_valid : range6Dense.all (validBase 13000001 22000000 1538) = true := by
  simp [range6Dense, range6Dense1_valid, range6Dense2_valid, range6Dense3_valid, range6Dense4_valid]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def range6Tail1 : List Base :=
  [⟨[(7, 1), (5, 1), (3, 2), (2, 3)], .all, none⟩,
   ⟨[(11, 1), (5, 1), (3, 1), (2, 4)], .all, none⟩,
   ⟨[(13, 1), (7, 1), (5, 1), (3, 1), (2, 1)], .all, none⟩,
   ⟨[(19, 1), (3, 2), (2, 4)], .all, none⟩,
   ⟨[(23, 1), (5, 1), (3, 1), (2, 3)], .all, none⟩,
   ⟨[(11, 1), (7, 1), (3, 2), (2, 2)], .all, none⟩,
   ⟨[(13, 1), (3, 3), (2, 3)], .all, none⟩,
   ⟨[(47, 1), (5, 1), (3, 1), (2, 2)], .all, none⟩,
   ⟨[(17, 1), (7, 1), (3, 1), (2, 3)], .all, none⟩,
   ⟨[(5, 1), (3, 2), (2, 6)], .all, none⟩,
   ⟨[(61, 1), (3, 1), (2, 4)], .all, none⟩,
   ⟨[(41, 1), (3, 2), (2, 3)], .all, none⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem range6Tail1_valid : range6Tail1.all (validBase 13000001 22000000 1538) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def range6Tail2 : List Base :=
  [⟨[(19, 1), (13, 1), (3, 1), (2, 2)], .all, none⟩,
   ⟨[(31, 1), (3, 1), (2, 5)], .all, none⟩,
   ⟨[(23, 1), (11, 1), (3, 1), (2, 2)], .all, none⟩,
   ⟨[(19, 1), (5, 1), (2, 5)], .all, none⟩,
   ⟨[(19, 1), (3, 4), (2, 1)], .all, none⟩,
   ⟨[(11, 1), (7, 1), (5, 1), (2, 3)], .all, none⟩,
   ⟨[(43, 1), (3, 2), (2, 3)], .all, none⟩,
   ⟨[(37, 1), (7, 1), (3, 1), (2, 2)], .all, none⟩,
   ⟨[(11, 1), (3, 2), (2, 5)], .all, none⟩,
   ⟨[(19, 1), (7, 1), (3, 1), (2, 3)], .all, none⟩,
   ⟨[(41, 1), (13, 1), (3, 1), (2, 1)], .all, none⟩,
   ⟨[(89, 1), (3, 2), (2, 2)], .all, none⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem range6Tail2_valid : range6Tail2.all (validBase 13000001 22000000 1538) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def range6Tail3 : List Base :=
  [⟨[(67, 1), (3, 1), (2, 4)], .all, none⟩,
   ⟨[(23, 1), (7, 1), (5, 1), (2, 2)], .all, none⟩,
   ⟨[(11, 1), (7, 2), (3, 1), (2, 1)], .all, none⟩,
   ⟨[(29, 1), (7, 1), (2, 4)], .all, none⟩,
   ⟨[(79, 1), (7, 1), (3, 1), (2, 1)], .all, none⟩,
   ⟨[(17, 1), (7, 2), (2, 2)], .all, none⟩,
   ⟨[(43, 1), (13, 1), (3, 1), (2, 1)], .all, none⟩,
   ⟨[(13, 2), (5, 1), (2, 2)], .all, none⟩,
   ⟨[(17, 1), (5, 2), (2, 3)], .all, none⟩,
   ⟨[(61, 1), (7, 1), (2, 3)], .all, none⟩,
   ⟨[(13, 1), (11, 1), (3, 1), (2, 3)], .all, none⟩,
   ⟨[(43, 1), (5, 1), (2, 4)], .all, none⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem range6Tail3_valid : range6Tail3.all (validBase 13000001 22000000 1538) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def range6Tail4 : List Base :=
  [⟨[(17, 2), (3, 1), (2, 2)], .all, none⟩,
   ⟨[(31, 1), (7, 1), (2, 4)], .all, none⟩,
   ⟨[(53, 1), (11, 1), (3, 1), (2, 1)], .all, none⟩,
   ⟨[(73, 1), (3, 1), (2, 4)], .all, none⟩,
   ⟨[(37, 1), (3, 1), (2, 5)], .all, none⟩,
   ⟨[(19, 1), (3, 1), (2, 6)], .all, none⟩,
   ⟨[(23, 1), (5, 1), (2, 5)], .all, none⟩,
   ⟨[(37, 1), (5, 2), (2, 2)], .all, none⟩,
   ⟨[(19, 1), (7, 2), (2, 2)], .all, none⟩,
   ⟨[(17, 1), (11, 1), (5, 1), (2, 2)], .all, none⟩,
   ⟨[(67, 1), (7, 1), (2, 3)], .all, none⟩,
   ⟨[(47, 1), (5, 1), (2, 4)], .all, none⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem range6Tail4_valid : range6Tail4.all (validBase 13000001 22000000 1538) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def range6Tail5 : List Base :=
  [⟨[(79, 1), (3, 1), (2, 4)], .all, none⟩,
   ⟨[(17, 1), (7, 1), (2, 5)], .all, none⟩,
   ⟨[(29, 1), (11, 1), (3, 1), (2, 2)], .all, none⟩,
   ⟨[(59, 1), (11, 1), (3, 1), (2, 1)], .all, none⟩,
   ⟨[(41, 1), (3, 1), (2, 5)], .all, none⟩,
   ⟨[(71, 1), (7, 1), (2, 3)], .all, none⟩,
   ⟨[(83, 1), (3, 1), (2, 4)], .all, none⟩,
   ⟨[(5, 3), (2, 5)], .all, none⟩,
   ⟨[(13, 1), (11, 1), (7, 1), (2, 2)], .all, none⟩,
   ⟨[(61, 1), (11, 1), (3, 1), (2, 1)], .all, none⟩,
   ⟨[(73, 1), (7, 1), (2, 3)], .all, none⟩,
   ⟨[(37, 1), (7, 1), (2, 4)], .all, none⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem range6Tail5_valid : range6Tail5.all (validBase 13000001 22000000 1538) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def range6Tail6 : List Base :=
  [⟨[(13, 1), (5, 1), (2, 6)], .all, none⟩,
   ⟨[(19, 1), (11, 1), (5, 1), (2, 2)], .all, none⟩,
   ⟨[(11, 1), (3, 1), (2, 7)], .all, none⟩,
   ⟨[(53, 1), (5, 1), (2, 4)], .all, none⟩,
   ⟨[(19, 1), (7, 1), (2, 5)], .all, none⟩,
   ⟨[(41, 1), (13, 1), (2, 3)], .all, none⟩,
   ⟨[(19, 2), (3, 1), (2, 2)], .all, none⟩,
   ⟨[(11, 1), (5, 2), (2, 4)], .all, none⟩,
   ⟨[(17, 1), (13, 1), (5, 1), (2, 2)], .all, none⟩,
   ⟨[(79, 1), (7, 1), (2, 3)], .all, none⟩,
   ⟨[(43, 1), (13, 1), (2, 3)], .all, none⟩,
   ⟨[(23, 1), (7, 2), (2, 2)], .all, none⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem range6Tail6_valid : range6Tail6.all (validBase 13000001 22000000 1538) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def range6Tail7 : List Base :=
  [⟨[(13, 1), (11, 1), (2, 5)], .all, none⟩,
   ⟨[(29, 1), (5, 1), (2, 5)], .all, none⟩,
   ⟨[(83, 1), (7, 1), (2, 3)], .all, none⟩,
   ⟨[(97, 1), (3, 1), (2, 4)], .all, none⟩,
   ⟨[(59, 1), (5, 1), (2, 4)], .all, none⟩,
   ⟨[(37, 1), (2, 7)], .all, none⟩,
   ⟨[(23, 1), (13, 1), (2, 4)], .all, none⟩,
   ⟨[(11, 2), (5, 1), (2, 3)], .all, none⟩,
   ⟨[(19, 1), (2, 8)], .all, none⟩,
   ⟨[(47, 1), (13, 1), (2, 3)], .all, none⟩,
   ⟨[(11, 1), (7, 1), (2, 6)], .all, none⟩,
   ⟨[(29, 1), (11, 1), (2, 4)], .all, none⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem range6Tail7_valid : range6Tail7.all (validBase 13000001 22000000 1538) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def range6Tail8 : List Base :=
  [⟨[(19, 1), (17, 1), (2, 4)], .all, none⟩,
   ⟨[(59, 1), (11, 1), (2, 3)], .all, none⟩,
   ⟨[(41, 1), (2, 7)], .all, none⟩,
   ⟨[(83, 1), (2, 6)], .all, none⟩,
   ⟨[(61, 1), (11, 1), (2, 3)], .all, none⟩,
   ⟨[(13, 2), (2, 5)], .all, none⟩,
   ⟨[(31, 1), (11, 1), (2, 4)], .all, none⟩,
   ⟨[(43, 1), (2, 7)], .all, none⟩,
   ⟨[(53, 1), (13, 1), (2, 3)], .all, none⟩,
   ⟨[(11, 1), (2, 9)], .all, none⟩,
   ⟨[(89, 1), (2, 6)], .all, none⟩,
   ⟨[(23, 1), (2, 8)], .all, none⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem range6Tail8_valid : range6Tail8.all (validBase 13000001 22000000 1538) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def range6Tail9 : List Base :=
  [⟨[(67, 1), (11, 1), (2, 3)], .all, none⟩,
   ⟨[(17, 1), (11, 1), (2, 5)], .all, none⟩,
   ⟨[(47, 1), (2, 7)], .all, none⟩,
   ⟨[(97, 1), (2, 6)], .all, none⟩,
   ⟨[(71, 1), (11, 1), (2, 3)], .all, none⟩,
   ⟨[(29, 1), (11, 1), (5, 1), (2, 2)], .all, none⟩,
   ⟨[(101, 1), (2, 6)], .all, none⟩,
   ⟨[(103, 1), (2, 6)], .all, none⟩,
   ⟨[(79, 1), (11, 1), (2, 3)], .all, none⟩,
   ⟨[(113, 1), (2, 6)], .all, none⟩,
   ⟨[(127, 1), (2, 6)], .all, none⟩,
   ⟨[(103, 1), (11, 1), (2, 3)], .all, none⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem range6Tail9_valid : range6Tail9.all (validBase 13000001 22000000 1538) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def range6Tail10 : List Base :=
  [⟨[(137, 1), (11, 1), (2, 3)], .all, none⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem range6Tail10_valid : range6Tail10.all (validBase 13000001 22000000 1538) = true := by
  decide +kernel

private def range6Tail : List Base := range6Tail1 ++ range6Tail2 ++ range6Tail3 ++ range6Tail4 ++ range6Tail5 ++ range6Tail6 ++ range6Tail7 ++ range6Tail8 ++ range6Tail9 ++ range6Tail10

private theorem range6Tail_valid : range6Tail.all (validBase 13000001 22000000 1538) = true := by
  simp [range6Tail, range6Tail1_valid, range6Tail2_valid, range6Tail3_valid, range6Tail4_valid, range6Tail5_valid, range6Tail6_valid, range6Tail7_valid, range6Tail8_valid, range6Tail9_valid, range6Tail10_valid]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def range6Sparse1 : List SparseBlock :=
  [(0, [2476016351, 8988430498, 11647604097, 11881796600]),
   (16384, [49570091, 15815844072, 16655926201, 16750248397]),
   (32768, [2763293736, 8467350323, 13362151544, 15870292131]),
   (49152, [3338708282, 4924383730, 9541322216, 15389274290]),
   (81920, [6544298620, 8488351107]),
   (98304, [2887890277, 13015081173]),
   (114688, [879825003, 3654504919, 10443858538, 10499609527]),
   (131072, [4358210841, 4515435669, 13903123944]),
   (147456, [10543173, 185717140, 8493818921]),
   (163840, [4258419495, 8926745180, 13469102356]),
   (180224, [10684158535]),
   (196608, [628098331, 3895501400, 9865221498, 15773761944]),
   (212992, [1437762760, 14652883181]),
   (229376, [2477790003, 10378875094, 11099288316]),
   (245760, [3778306547, 5659308759]),
   (262144, [5243933983, 8650060252, 8996139512, 12424815455, 14472634517]),
   (278528, [5324776729]),
   (294912, [9082012823, 12980368659]),
   (311296, [3214201180, 4410351646, 8747603309, 13105119622, 15494997132, 16745784581]),
   (327680, [15899907432]),
   (360448, [10085286533]),
   (376832, [7334007365, 8445288733, 9910387347, 16689336322]),
   (393216, [841155877, 5974066159, 13879264649, 15581881337]),
   (409600, [7210066346, 9301959979, 11362492605]),
   (425984, [7211372903]),
   (442368, [2637210179, 9736179959, 10091679826]),
   (458752, [2382370138]),
   (475136, [1253376787]),
   (491520, [15165821419, 16974688834]),
   (507904, [10456458722]),
   (524288, [1835323629, 6506799143, 13456467195, 14672990671]),
   (540672, [2950844733, 12652404981, 15423615735]),
   (557056, [9165721876, 15644767434, 16910680832]),
   (573440, [4648378380, 15218041564]),
   (589824, [9147929362, 15898825446, 16295924663]),
   (606208, [9861932100, 16269010419]),
   (622592, [314577378, 503321018, 3920737672, 13395731019]),
   (638976, [447897708, 11898234008, 13275210402]),
   (671744, [5012320930, 6050414806, 14320513695]),
   (688128, [15367935137]),
   (704512, [3396719024]),
   (720896, [3392524600, 4757746652, 9051665713]),
   (737280, [1114678763, 4331884616]),
   (753664, [722810095, 8890934755, 8901473023]),
   (770048, [187019525, 10237562936, 15962801067]),
   (786432, [1859187719, 15339668047]),
   (802816, [1994433598, 5453746908, 13969249022]),
   (819200, [4286592362, 8103437601, 11018478585]),
   (835584, [972296843, 5627859408, 13788078420]),
   (884736, [14350881230]),
   (901120, [5529543839]),
   (933888, [1117074332, 3888406681, 16766866061]),
   (950272, [6130303694, 7014315439, 7498654192, 16600203984]),
   (966656, [2613272825, 10640195843]),
   (983040, [2454815332, 3762426649, 4712362973, 15527641585]),
   (999424, [6744482362, 8455758913, 15919830446]),
   (1015808, [454349263, 3867443626, 12528440121]),
   (1032192, [5404750934]),
   (1064960, [2294571266, 3972063850]),
   (1081344, [9940571642]),
   (1114112, [2354238807, 16168007048]),
   (1130496, [14077400028]),
   (1146880, [1558250026, 4717674755, 10383062429]),
   (1163264, [2549158576, 5493642448]),
   (1212416, [4267939133, 16252969977]),
   (1228800, [15495967221]),
   (1245184, [5412967333, 5790597734, 9653334829, 15564083587]),
   (1261568, [397473011, 13940831099]),
   (1277952, [6386921523, 13407212333]),
   (1294336, [766571528, 9665836133, 10115970464, 13758558255, 15664809112]),
   (1310720, [3813855884, 4195509196, 5062645194]),
   (1327104, [13508116757, 14838469296]),
   (1343488, [14536573195, 15167971343]),
   (1359872, [9191875318, 13795217641, 14616420856]),
   (1376256, [400695485, 3599053553, 9877902009, 11146376494]),
   (1392640, [933409214, 5036356451, 8502043970]),
   (1409024, [3505452000, 4486975704, 6582063428, 10225754577, 12062900314]),
   (1425408, [863068244]),
   (1441792, [4802671209, 6900815047]),
   (1458176, [2760004209, 6349431024, 9196298358]),
   (1474560, [742748393, 6771717429]),
   (1490944, [5315351460, 11738870899]),
   (1507328, [10171618450, 11896140895]),
   (1523712, [686055645, 2397479646, 13134505118]),
   (1540096, [2855335043, 8464217354, 12097660044]),
   (1556480, [14298784594]),
   (1572864, [13788012935, 13907391371]),
   (1589248, [68514380, 1084339430, 5466346684, 9059795745, 10370797925, 12770854371]),
   (1605632, [2578571327, 2942534621, 3810661221, 6365959248, 10508075204, 16513106018]),
   (1622016, [877768964, 3120747033, 4023701671, 11414803949, 13895742418, 13904360665, 16207921740]),
   (1638400, [11755782696, 13919851987]),
   (1654784, [3632308650, 9284489998]),
   (1671168, [664015039, 7581324142]),
   (1687552, [242241944, 15787687962]),
   (1703936, [8538616992, 8752615720]),
   (1720320, [468783771, 1485050305, 17116095635]),
   (1736704, [213160403, 3421697307, 6164689195, 9282114617, 16265859585]),
   (1753088, [8051077502, 13531886780]),
   (1769472, [5168567471, 11837485503]),
   (1785856, [9128044031, 9505698172, 10947227849]),
   (1802240, [6208660239, 6245586041, 13577003721]),
   (1818624, [3595862263, 5341635501, 13272093119, 14409557341]),
   (1835008, [115610590, 3931304868, 6441689323]),
   (1851392, [9580172641, 16478557032]),
   (1867776, [3507622991, 9082971174]),
   (1884160, [8992699553, 14737741264]),
   (1900544, [1360318863, 1984029953]),
   (1933312, [3915620830, 11921575999]),
   (1949696, [529642175, 12116350200]),
   (1966080, [7509120463, 8641450623, 13089486083]),
   (1982464, [15732876793]),
   (1998848, [2735043937, 4981003165, 5188681906, 6362805634, 14767424067]),
   (2015232, [4099223767, 7068823895, 15058801951]),
   (2031616, [2579543417]),
   (2048000, [9574634867]),
   (2064384, [717542210, 2369073976, 6159454965, 14432915538]),
   (2080768, [3759244047, 10861531693]),
   (2097152, [507892498, 4785852690, 7456543931, 9557913747, 12379895229]),
   (2113536, [1258443553, 14027097263]),
   (2129920, [3437580589, 7938920611]),
   (2146304, [12433293996, 13782865354, 15201395852]),
   (2162688, [1903460971, 3077624528, 14275498181]),
   (2179072, [7681909438, 12343104008]),
   (2195456, [146858665, 3172229484, 8095159377, 15896768561]),
   (2211840, [15459317200]),
   (2228224, [4041507613, 9887121732]),
   (2244608, [17076420916]),
   (2260992, [163689081, 759325638, 8110089389, 9569714766, 11677262753]),
   (2277376, [3321077888, 7948550402, 8163262719, 9785639794]),
   (2293760, [1099194410, 2030338465]),
   (2310144, [3215996179, 5779785210, 7405180334, 14102488575, 14553228299]),
   (2326528, [8486392388, 9414381910, 10742674404]),
   (2359296, [17097401772]),
   (2375680, [5831479887, 6897877558]),
   (2392064, [9030493090, 11989570630, 14047846676]),
   (2408448, [5304750872]),
   (2424832, [16794334081]),
   (2457600, [745878000, 2171655056, 3383796968, 3781514286, 5134008993, 5380297832, 10812194928]),
   (2473984, [4044711055, 12789747767]),
   (2490368, [2370097842, 3748716955, 5430760691, 9919930953]),
   (2506752, [2431963744, 15200485882]),
   (2523136, [4614091745, 12352467625, 13406155276]),
   (2539520, [7488148484]),
   (2555904, [622966070, 15145644793, 15360918239, 16936960666]),
   (2572288, [7825761504, 13960037580, 14479053018]),
   (2588672, [354423717, 13494346148]),
   (2605056, [484631678, 6110111019, 8855540391, 16270852468]),
   (2621440, [13985964566, 14138033555, 14240768348]),
   (2637824, [3323232559, 16236287289]),
   (2654208, [9456276613, 9682744293, 16002445972]),
   (2670592, [10663121052, 11764277432]),
   (2686976, [498360360, 1855992518, 10177774406]),
   (2703360, [976278392, 10232051022]),
   (2719744, [1503814634, 4450267305, 6271665396]),
   (2736128, [6191960292]),
   (2752512, [2919593338, 3995202893, 5687705938, 12825489483, 16959722525]),
   (2768896, [6508553152, 11824845748]),
   (2785280, [6497273225, 6629282334, 8192811623]),
   (2801664, [573662132, 4291121746, 8154817679, 10730206671]),
   (2818048, [13372511735]),
   (2834432, [16305500957]),
   (2850816, [9815725004, 10886362094, 16719831423]),
   (2867200, [2094363124, 5859730057, 8851218623, 10515386649, 11276449238]),
   (2883584, [470901207, 4544582430, 7176876706, 9712267357, 10938963210, 12791935280]),
   (2899968, [4449267736]),
   (2916352, [4780569339, 5976051763, 14308988381]),
   (2932736, [1394963382]),
   (2949120, [5650055554]),
   (2965504, [11484123322, 13120000618, 13308822025, 16844686257]),
   (2981888, [5888808282, 8042668605, 13288723740])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem range6Sparse1_valid :
    range6Sparse1.all (sparseValid 13000001 0 range6Tail) = true := by
  decide +kernel

private def range6Extra1 : List Exception := []

private theorem range6Extra1_valid : range6Extra1.all (validException 13000001) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem range6Covered1 :
    Covered 13000001 0 3000000 1538 range6Dense range6Sparse1 range6Extra1 := by
  unfold Covered
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def range6Sparse2 : List SparseBlock :=
  [(0, [5933273510, 12706701765, 14256705961, 14348718185, 16796132150]),
   (16384, [8322737439, 14763000384]),
   (32768, [5434824123, 10237588259, 12077617670, 15690896777]),
   (49152, [6464541479]),
   (65536, [13835973107]),
   (81920, [7343559112, 7535268101, 10445185948, 10822619308]),
   (98304, [4627559092, 16739516617]),
   (114688, [12934471739]),
   (131072, [297853225, 14864750010]),
   (147456, [4938973645, 8053379585, 12931093433]),
   (163840, [810816967]),
   (180224, [1876279668, 7579300377, 14147499273, 14446383820]),
   (196608, [6735221963, 7864635705, 9377568192, 11298432112, 15254823017]),
   (212992, [832865638]),
   (229376, [4634858258, 5984580840, 7481938971, 16286777849]),
   (245760, [11394094229]),
   (262144, [10189210839]),
   (278528, [5560795376, 5846107312, 6684693952, 13440689637]),
   (294912, [6914606422, 7697715612, 17003873546]),
   (311296, [2689639063]),
   (327680, [7214379874, 7243686041, 11479921321, 16705233907]),
   (344064, [13992513601, 15794844240]),
   (360448, [5964465073, 9005388786]),
   (376832, [3002216859]),
   (393216, [3080106319]),
   (409600, [3148996647, 12243296538, 16699757757]),
   (425984, [1624572532, 8623625329, 15405789801]),
   (442368, [2138047776, 7081301100, 9545229248]),
   (458752, [1175749644, 2563077250, 7995536092, 10858189027, 10927363031, 14020522899, 15193179580]),
   (491520, [1308734849, 2850165438, 3545678820, 8279896625, 12762514152, 13501600969]),
   (507904, [13567565971, 17143498215]),
   (524288, [1193608374, 3909132666, 5912155086, 12313768603]),
   (540672, [14832178444, 15131123774, 15521091894]),
   (557056, [11398063597, 12632306016, 14268322672, 15454138422]),
   (573440, [4263777509, 11034207528]),
   (606208, [2805289208]),
   (622592, [7818531153]),
   (638976, [3397755505, 8205304204, 16656749076]),
   (655360, [2062693339, 4900132015, 13947220695]),
   (671744, [5038412535, 12889285842, 13644357689]),
   (688128, [2909909547]),
   (704512, [4151579899, 13258461609]),
   (737280, [1212211674, 7729206280, 11315540912]),
   (753664, [2712720883]),
   (770048, [1250033697, 2873467474, 7472427533, 9545483488, 16875087079]),
   (786432, [12835659788, 13784768822, 14115034007]),
   (802816, [6617633115, 13322256783, 14771520736, 16124089308]),
   (835584, [2361447362]),
   (851968, [5359464528, 5479166911, 9341825991, 16156472250]),
   (868352, [3349193493, 11383505745]),
   (884736, [5285151706, 11104539598, 11318461237]),
   (901120, [6766683351, 9112188101, 15032623953]),
   (917504, [8997893367, 11418059676]),
   (933888, [9199170871]),
   (950272, [2144530599, 3038778085, 3456226489, 6596731219, 12610503654, 12660618453]),
   (966656, [7783642112]),
   (999424, [143872079, 5881844671, 5928759790, 12852723887]),
   (1015808, [4189102515, 6501225201, 7636833432]),
   (1032192, [2903625812, 7302406441, 8007017489, 15481217369]),
   (1064960, [6141637900, 13852779315]),
   (1081344, [8946639874, 12894475103, 15033791692]),
   (1097728, [4248961945, 6690034962]),
   (1114112, [12681630078]),
   (1130496, [12155203985]),
   (1146880, [4199551927, 10556207416]),
   (1163264, [11357253640, 11829116991]),
   (1179648, [8732872874]),
   (1196032, [1729483727, 16054866352]),
   (1212416, [592581671, 3986874629, 10863542833, 16995328309]),
   (1228800, [9608200531, 11480064978]),
   (1245184, [5567185300]),
   (1261568, [1331827390, 7343288595, 9259037150, 13299344488]),
   (1277952, [15021990233]),
   (1294336, [2862809589, 4353844046, 5627765312]),
   (1310720, [3693109253, 6572741506, 7299403852, 15726896078, 16563593970]),
   (1327104, [2655114265, 4327527547, 10378097180, 11494871798]),
   (1343488, [1455710761, 5618368926, 5806109100]),
   (1359872, [13074924508, 15169880744]),
   (1376256, [10014040349, 15990817797]),
   (1392640, [3015815961, 10156847310, 14463160431, 16696841187]),
   (1409024, [1402110687, 9051574986]),
   (1441792, [3610309859]),
   (1458176, [2644664917, 10435547850]),
   (1474560, [5857497174]),
   (1490944, [2041618771]),
   (1507328, [8806297757, 13490147484, 16204865918, 16425087898]),
   (1523712, [1695675012, 4345352858, 4675658808, 5021688492, 14995952500, 15713083519, 16060072521]),
   (1540096, [5667918292, 8170545985, 9751839113, 13355979116]),
   (1556480, [5452657818, 7805669986, 9167996272, 11432981739]),
   (1572864, [1145311913, 5072008551, 10082120539]),
   (1605632, [2599706955, 9448772451, 13014987682]),
   (1622016, [6596841664, 15783224274]),
   (1638400, [321012477, 2780103411, 4001464746, 11034366003, 15252918469, 16322503262]),
   (1654784, [6632374967, 8466584437, 9895460924]),
   (1671168, [136372254, 4813099966]),
   (1687552, [769892733, 4356132886, 6579986744]),
   (1720320, [10541663415]),
   (1736704, [3777266678, 9591382976, 10469139173, 12884140475, 15479361734]),
   (1753088, [2378216754, 15396361264]),
   (1769472, [2302935154, 2863871128, 2919346913, 5902581892]),
   (1785856, [10685141117, 12871566808, 13868528693]),
   (1802240, [2672066738, 9228575332, 13501506585]),
   (1818624, [10925462595, 11287212665, 13628511492, 14404583807, 14898296121]),
   (1835008, [4637876720]),
   (1851392, [482529882, 1660986554, 8076264189]),
   (1867776, [1630675139, 8126611957, 8226374903, 9147847442, 9255829963, 10456691522, 16153579895]),
   (1900544, [4878030009, 7774278558, 10788897260, 14075221360]),
   (1916928, [590414587]),
   (1933312, [5233661376, 15927874318, 16268935520]),
   (1949696, [10255085737, 14792557832]),
   (1966080, [2042724697]),
   (1982464, [4271957078, 8140280515]),
   (1998848, [3182477384, 8765219403]),
   (2015232, [2297512416, 5358227918, 8169813403, 13762687508]),
   (2031616, [1270011088, 1845760881, 2072286026, 7775487184]),
   (2064384, [340059529, 4251025486, 9481360182]),
   (2080768, [2519785832, 3283275995, 13891690778]),
   (2097152, [8974787744]),
   (2113536, [1331790382, 2692813665, 16442864428]),
   (2146304, [14506361478, 14993707323]),
   (2162688, [419443738, 1019360130]),
   (2179072, [3957474381, 9971147671, 15995380461]),
   (2195456, [15903907843]),
   (2211840, [4433437137]),
   (2228224, [1428202294]),
   (2244608, [15627083860, 16148390929]),
   (2260992, [8311341741, 14288098325, 16752148945]),
   (2277376, [3633358111, 12454106180, 15860069079]),
   (2293760, [3521237574, 3540260234, 10504901206]),
   (2359296, [148931757]),
   (2375680, [11997078988, 14944490089, 15234109882]),
   (2392064, [9596666177, 9929323924, 9995378841, 12606247902]),
   (2408448, [5882774150, 9152013233, 9159369776, 10805956940]),
   (2424832, [703746715, 9634460274, 10597294438, 14655243473]),
   (2441216, [845156589]),
   (2457600, [2177110386, 2482172736, 5873340879, 9475052882]),
   (2473984, [1063354926, 4906406955]),
   (2490368, [3644097816, 10721801487, 14900363318, 15262077576]),
   (2506752, [2627780653, 4373668800, 4473565909, 8389845708]),
   (2523136, [2453766921, 3869405301, 8432968806]),
   (2539520, [2220930238, 3823259965, 4695720254, 10985993524]),
   (2555904, [2048054095, 11517657745, 16241660956]),
   (2572288, [7715820926]),
   (2588672, [7450304524, 17025872327]),
   (2605056, [5193667199, 16143938898]),
   (2621440, [2399457633, 9263191285, 12214054970]),
   (2654208, [3177337485, 6766662999, 7785943580, 7925285629]),
   (2670592, [5048140637, 17010001262]),
   (2686976, [309658928, 2513462372]),
   (2703360, [793134489, 918742002, 2461009384, 7886460108, 16663032419]),
   (2719744, [785670599, 3978626501, 5111026854]),
   (2736128, [293712497, 13510927412, 15443628881]),
   (2752512, [14748284332]),
   (2768896, [5349987741]),
   (2785280, [3147157852, 3597762704, 17058308537]),
   (2801664, [3674600161, 6000092021, 15217033633]),
   (2818048, [15976166610]),
   (2850816, [2655380370]),
   (2867200, [3290629221, 4894795138, 5545059258]),
   (2883584, [1052824377, 12118545028]),
   (2899968, [1497723785, 3973116871, 16943002974]),
   (2916352, [5752726430]),
   (2932736, [1659134382, 15566221927]),
   (2949120, [11747295331, 15299854400]),
   (2965504, [3903096117, 4469297534, 9027506735, 14692943129]),
   (2981888, [3055735501, 11753673356, 11885949035])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem range6Sparse2_valid :
    range6Sparse2.all (sparseValid 13000001 3000000 range6Tail) = true := by
  decide +kernel

private def range6Extra2 : List Exception := []

private theorem range6Extra2_valid : range6Extra2.all (validException 13000001) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem range6Covered2 :
    Covered 13000001 3000000 3000000 1538 range6Dense range6Sparse2 range6Extra2 := by
  unfold Covered
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def range6Sparse3 : List SparseBlock :=
  [(0, [7956672962, 12376376787]),
   (32768, [1051988248, 8079544655]),
   (65536, [13752431667]),
   (81920, [8909936039]),
   (98304, [1893791197, 9069417052, 12272591778]),
   (131072, [1530062307, 2783019422, 10967384392]),
   (147456, [14609056706, 15191069595]),
   (180224, [15951078066]),
   (196608, [4729111998, 8260801661, 10107638547]),
   (229376, [3502433289, 11596264867, 13364441119]),
   (245760, [10010759240, 12910211569, 13375930866]),
   (262144, [1131533691, 2314560635, 13654851902, 15746848252, 16409212220]),
   (278528, [13342254473, 14953046985]),
   (294912, [5961282028]),
   (311296, [5790523830]),
   (327680, [6670110804, 9639846543, 12533765148]),
   (344064, [6945886778]),
   (360448, [2798793236, 6768824720, 8502150329, 16193507864]),
   (376832, [3228849467, 15324185069]),
   (393216, [2721402931, 8000692470, 11744093306, 14105772857, 14313411414, 15830517212]),
   (409600, [7215371396]),
   (425984, [15051416218, 16708162814]),
   (442368, [9075740896, 16226746680, 16759416144, 16908505972]),
   (458752, [832898453, 7712338952, 16404272201]),
   (475136, [461414634, 492991886, 7158726920, 11179971981, 16554156120]),
   (491520, [3644876178, 11866047698, 11941335490]),
   (507904, [10383151870]),
   (540672, [8009094046]),
   (557056, [11714732041, 15230853140]),
   (589824, [1690611769, 15138402404]),
   (606208, [1455784242, 2776945137, 10412442374, 13456737612]),
   (622592, [6217302908]),
   (638976, [4781802650, 7147221769, 13319364990]),
   (655360, [1505944450, 1521603960, 3273781365, 4253078449, 5489300632, 5733803225, 6803580362]),
   (671744, [1019237538, 2121397016, 10614805907, 11423482525, 11630916937]),
   (688128, [9085953503, 14766179782]),
   (704512, [2418234501, 4890919994]),
   (720896, [5575546068, 12137607851, 14129583211]),
   (737280, [7411602345, 11999011647, 13470401261, 13895008963, 16619012156]),
   (753664, [7263634107, 10550993022, 10656747912, 13226874205, 13266641786]),
   (770048, [11508544379, 13783589383]),
   (786432, [2884960699]),
   (802816, [6183768703, 8348804341, 11534603578, 12522284270]),
   (819200, [5066043643, 6368122183, 9332330514, 15648195475, 16208011631]),
   (835584, [5722345903]),
   (851968, [7728125310]),
   (884736, [9396426204]),
   (901120, [4091728494, 5534441941, 13454337224, 15653197210]),
   (917504, [5607055608, 6296703396, 6337749517, 9796989120, 10866565512, 11061765540, 12134257753]),
   (933888, [4068631050, 4564821007, 15209935743]),
   (950272, [1242591679, 15161676296, 16593023002, 16983130393]),
   (966656, [13962191171, 15361758085, 16919838897]),
   (983040, [3797013823, 6798307555, 11425579290]),
   (999424, [4371779599]),
   (1015808, [2716078350, 15674262233]),
   (1032192, [11567169744, 11989516870, 13570802734]),
   (1048576, [3676500325, 8851092508]),
   (1081344, [8081757683, 12168004361]),
   (1097728, [13069775985, 17165475909]),
   (1114112, [1778520705, 2874228823, 7743041777, 15352582636, 17051181700]),
   (1130496, [767694146, 12709008609]),
   (1146880, [5141266475, 5435064384, 9131241705]),
   (1163264, [5827203623, 12003103467, 13335852445]),
   (1179648, [461394146]),
   (1196032, [9264173443, 12589417198, 14217908315, 15839813829]),
   (1245184, [1449485358, 14557553032]),
   (1261568, [4480951759, 14672859852]),
   (1277952, [8714854475, 11706393377]),
   (1294336, [6743577163, 6781359587, 7476641813]),
   (1310720, [5345793269, 9356849395]),
   (1327104, [9409979286, 16422851230]),
   (1343488, [66315008, 11802050987, 15576834960]),
   (1359872, [3650359548, 5060568165, 7540364048]),
   (1376256, [14854321485, 16373842048]),
   (1409024, [4770083511, 8513499467, 10960950460, 14575350114]),
   (1425408, [6511924149, 10129510697, 12536791769, 14682170382]),
   (1441792, [2751575329, 3585430952, 14815716204]),
   (1458176, [6598001017, 8582783228]),
   (1474560, [677454061, 4237562988]),
   (1490944, [9895531956, 10587853164]),
   (1507328, [164697207, 10810860462, 12355412400, 15063114375, 16994402432]),
   (1523712, [2177110754, 5146481721, 5619344827, 7188132587, 8401196377, 10135687653, 12458185919]),
   (1540096, [398610553, 7404254711]),
   (1556480, [970077428, 9957634122, 10964047121]),
   (1572864, [4652827876, 6714050024]),
   (1589248, [7759582569, 10483991709, 14161368015]),
   (1605632, [457298882, 5282858366, 10932805845, 14774440533]),
   (1622016, [6144779374, 7782912446]),
   (1638400, [7301275651, 10880377041]),
   (1654784, [2833413533, 3763667204, 5696033674, 10804568289, 15717242164, 16425264289]),
   (1671168, [4313059375, 15983804536]),
   (1687552, [250827643, 2594288870, 10097119463, 10185953349]),
   (1720320, [4630827009, 5816635984, 11000905907, 15530755016]),
   (1736704, [7368385923]),
   (1753088, [13694668905]),
   (1769472, [12749930939]),
   (1785856, [2276717256, 8511619492, 13280326303]),
   (1802240, [6368329951, 8793715749, 10298114183, 12453037169]),
   (1818624, [956567978, 6096573517, 12922802409, 17009013927]),
   (1835008, [8886740024]),
   (1851392, [11612984088]),
   (1867776, [189092434, 1568674954, 2375344671, 8946602665, 9832510956]),
   (1884160, [3010502992, 5067822412]),
   (1900544, [86172693, 8728502737, 14346657861, 17127596686]),
   (1916928, [5263061864, 10048561803, 14009196961, 14877361337, 15991005718, 16565671005, 17011061280]),
   (1933312, [782438598, 2688843881, 10109678716, 10358923408, 15822181404]),
   (1949696, [6792738013, 8220971633]),
   (1966080, [5445595999, 9537958506, 11743146624, 12611367219]),
   (1982464, [12047446156]),
   (1998848, [697357023, 6255104391, 8708603908, 13052891873]),
   (2015232, [7417984229, 11664655689]),
   (2031616, [7190372527]),
   (2048000, [1108472700, 4178706623, 16988353212]),
   (2064384, [1120969415, 10975556931]),
   (2080768, [2556723950, 7990256642]),
   (2097152, [5286090028]),
   (2113536, [11686741471, 13408183256, 13539325249]),
   (2129920, [12890411703, 16643143169]),
   (2162688, [15380709922]),
   (2179072, [5840740374, 6222291358, 11125534917]),
   (2195456, [9853687239, 12537983396]),
   (2211840, [987902174, 7185999168, 13197411606, 16982782866]),
   (2228224, [5262844627, 13997851143]),
   (2244608, [3873509518, 7249162351, 15387951800]),
   (2260992, [3417469480, 3794838467, 7700878266, 9947054558]),
   (2277376, [9127990223]),
   (2293760, [1055187518, 2190602404, 9650058563, 9941898364, 10891703779]),
   (2310144, [2856637074, 13824446865, 14983398508]),
   (2326528, [14010152396]),
   (2342912, [124827115, 6699508555]),
   (2359296, [1787864252, 2655146546, 3722499518, 4967293980, 16694562988]),
   (2375680, [8049226649]),
   (2392064, [15276970159]),
   (2408448, [14187561749]),
   (2424832, [74776944, 12928221948]),
   (2441216, [4981023005, 7256187690, 7583322673, 11477017839]),
   (2457600, [10258370864]),
   (2473984, [4702167273, 6469886101]),
   (2490368, [1817337883, 9183540686, 13351784711]),
   (2506752, [1280639364, 1702986538, 5889159905]),
   (2523136, [8410771908]),
   (2539520, [8715030699]),
   (2555904, [3284292066, 11727561450]),
   (2572288, [9358595092]),
   (2588672, [11077444146]),
   (2605056, [2055250385, 16405299924]),
   (2621440, [462476575, 2572485847, 7841546541, 10922107402, 11673063970]),
   (2637824, [1382142821, 9520133323]),
   (2654208, [6994161790, 9673380191, 10253030006, 12523438731, 13036994836]),
   (2670592, [6875575591, 7596036322, 8615453809, 10925163867]),
   (2686976, [10996471083]),
   (2703360, [2677232703, 7908504109, 8732758298]),
   (2719744, [1281417781, 1859126340]),
   (2736128, [2907918356]),
   (2752512, [3315659861, 3917562954, 4722841034, 8792494327, 12299940502, 14712897755]),
   (2768896, [2270433671, 4353742321, 12635477286, 14727439143]),
   (2785280, [1932883224, 12924805765, 14691956147]),
   (2801664, [1396892770, 4369654651, 6765426025]),
   (2818048, [1336988488, 4853171097, 6325081025, 7227970420]),
   (2834432, [5122479527]),
   (2850816, [4068516362, 7635895685, 8855650564, 16977637568]),
   (2867200, [3698512224, 5988757664, 8495887853]),
   (2883584, [1816270258, 3782500907, 5119386582, 6321922828]),
   (2899968, [2904654166, 7078203902, 7880344008]),
   (2916352, [10364485657]),
   (2932736, [10507842948, 16629510872]),
   (2949120, [5439108579]),
   (2965504, [2610016895, 5519999258, 10257498797, 16663982249]),
   (2981888, [3763483716, 9608332568, 10253316662, 13241619337])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem range6Sparse3_valid :
    range6Sparse3.all (sparseValid 13000001 6000000 range6Tail) = true := by
  decide +kernel

private def range6Extra3 : List Exception := []

private theorem range6Extra3_valid : range6Extra3.all (validException 13000001) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem range6Covered3 :
    Covered 13000001 6000000 3000000 1538 range6Dense range6Sparse3 range6Extra3 := by
  unfold Covered
  decide +kernel

private theorem range6Represents (n : ℕ) (hlo : 13000001 ≤ n) (hhi : n ≤ 22000000) : Represents n := by
  by_cases h1 : n < 16000001
  · exact block_sound range6Dense_valid range6Tail_valid
      range6Sparse1_valid range6Extra1_valid range6Covered1 n (by omega) (by omega) hhi
  by_cases h2 : n < 19000001
  · exact block_sound range6Dense_valid range6Tail_valid
      range6Sparse2_valid range6Extra2_valid range6Covered2 n (by omega) (by omega) hhi
  exact block_sound range6Dense_valid range6Tail_valid
      range6Sparse3_valid range6Extra3_valid range6Covered3 n (by omega) (by omega) hhi

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def range7Dense1 : List Base :=
  [⟨[(17, 1), (2, 8)], .all,
     none⟩,
   ⟨[(73, 1), (2, 6)], .all,
     none⟩,
   ⟨[(19, 1), (2, 8)], .all,
     none⟩,
   ⟨[(5, 3), (2, 5)], .all,
     none⟩,
   ⟨[(13, 1), (11, 1), (2, 5)], .all,
     none⟩,
   ⟨[(79, 1), (2, 6)], .all,
     none⟩,
   ⟨[(83, 1), (2, 6)], .all,
     none⟩,
   ⟨[(53, 1), (11, 1), (2, 3)], .all,
     none⟩,
   ⟨[(29, 1), (11, 1), (2, 4)], .all,
     none⟩,
   ⟨[(3, 5), (2, 4)], .all,
     none⟩,
   ⟨[(11, 1), (7, 2), (2, 3)], .all,
     none⟩,
   ⟨[(71, 1), (2, 6)], .all,
     none⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem range7Dense1_valid : range7Dense1.all (validBase 22000001 38000000 2001) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def range7Dense2 : List Base :=
  [⟨[(59, 1), (11, 1), (2, 3)], .all,
     none⟩,
   ⟨[(41, 1), (2, 7)], .all,
     none⟩,
   ⟨[(37, 1), (2, 7)], .all,
     none⟩,
   ⟨[(61, 1), (11, 1), (2, 3)], .bits 0x514289df925450c7cc1b1e414249df9b555ac7cc9b0e55cac9d4925412c68cc30e51424d969b161ac7cc5b1e5448c4db1b521b85c4df0c154a87d69a5c5ec7cdd09e1558d7dd9b4a1886c4dd9f85da975d9b5a5d8fcddf9fd50ad54c5b5655ccc58712845083cdc91a5546dddb9b1549c7450e86d19a5ecd9b0f5fc34dce9ed55adb5f924256430c4e9f95dadcdf920f5e8f8dde0fd15adfdfdb1e16cd0ddd13d6dacf53d3463fcded57bff3a3e7fd7efe5736edd79f8ffef7e6e7be55f7ff7cbe3fbef639de97ddfed7dba79dadfd3fff9cfcfd86feff787ce7e8ce2ee7bafe1c722f37efb4f6be57f77b7fedfeefffb77d5fd9edea9fbbfd27,
     none⟩,
   ⟨[(11, 1), (3, 1), (2, 7)], .bits 0xca2682c82412412413892092098490c924a648a4925124124b209229a6d0c914d24824824924124124921b20924d05905f26824c27964124564930921ba4904d249248269a412653493092092494cd84924864824967326324921ba092490cd04b2482482492512416c9209219a490d9a4b2c82496eb2616492493a9b492698492eb348ac924926164d2c9b0b249e4d0ed34924c64964b24524964921b24924da6d2c86492c934124924d2092492c945924d6c824924925324924da09a4b24904b24f6ca2ed2493412ed74f22936964d2692c9e4b6cfa4924925decb34d27924926b3c92d974b2e924b24fa6b2492c9269a4964936d24926966f,
     none⟩,
   ⟨[(31, 1), (11, 1), (2, 4)], .bits 0x4218c2124688c8190ea3dc3a9ef2d4430069183244c0929892984600c83202a2cceb96b39c7f0e6890224214d29c808e4a40d84718e3c8fd9ce240694ecc0a2cd608969d5a1a4eab082f06f6d6921668cc7e44d118b8d61c86cd8a574e2a948588a6d4431eeb826646d982bc508a86d5d87c5e03d4b29e63c46ceae43aa3f698668ff88d66ac7c7c10b6fecc86737c7e6ed9d89276864099aaaa46431c3216f7a44f16bbae2b6e75768432f4bad1e2d62e6ac0c81ea5b6bca4a372377cdffaabd8a71e9ba0677eba50efe42dc0bebe146adbf9e77c223fb3aa8ffc3dcca201fb9b2bbd890d6762f7ad58f78aea2cb52f25b3277706c57277fe67,
     none⟩,
   ⟨[(31, 1), (11, 1), (3, 1), (2, 2)], .all,
     none⟩,
   ⟨[(23, 1), (13, 1), (2, 4)], .all,
     none⟩,
   ⟨[(43, 1), (2, 7)], .bits 0x373741075a00368020ad75e3ee001e60311900805c3284e0204cb5e9c50414edf2d0a182d4253e40100359b51f000b91228080e0700b3c6c202e5320490600f8870590215d3a9ec82006d4219d8607eb8ff88148665a4602221ef387bf4626a33fa3900444a9a662261723eaa5c4230bc7ecd89460d6aed2164a896f2bc4a29e4fb6e850472e727b1321136b4e033c56609665af0534902fa786429c1756bdae224f619d367b159a9c4060e8752703b62d4b5f8f5e125e7e150366ed,
     none⟩,
   ⟨[(11, 1), (2, 9)], .bits 0x38c78608061a8821c108958073dad00830c445c528f10814ce5a5e1842356ba40228c44001ce70225082202002108610640f28852104026292c2c0481988c403b6c54a191f40430bc508c6006232b3145a6a224fa017090084e24aabd62fc7457da16680e14c104e4c07041400820001100c241ce20a434a6b0ce9d06b6e404d26c10a301261f5506c811e0565c04800532a62cc800b0c80082342d3e526e4258218e428700f71d84069498e3293022442180454819e444487027440f7923f480980660104f6d0450c4f0a842806e33186898440a262023125eee14869c2f5e1908f200400d66bc102ce0121b70060e0444840471aeaa001008d,
     none⟩,
   ⟨[(37, 1), (7, 1), (2, 4)], .all,
     none⟩,
   ⟨[(11, 1), (5, 2), (2, 4)], .all,
     none⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem range7Dense2_valid : range7Dense2.all (validBase 22000001 38000000 2001) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def range7Dense3 : List Base :=
  [⟨[(11, 2), (5, 1), (2, 3)], .bits 0x21084000842108400084210840008425084000842928400085210842008421484200c4a10a4200eca1084200c42108420084210c4200842128420084210a43008421884a0084210a42008421084a00842149420084214842028423086200842108420084610842008421484a008421084200842108420084210842008421084200842108620084210842008421084200842108420084a1084200a42108620084210842008429484200842108420084210842108c29094210842188423084e1084210842348429284218a4a1084210842108521484210842108421084a10842308421084210842108421084210842118421284210842109621086,
     none⟩,
   ⟨[(89, 1), (2, 6)], .bits 0xf80141180020010200050040218033927256004902202010001a4070000005410042410002100111804260412000340240160800015020830a04010509c0b283020e014420009900000b014430202290182401200840348da002035200242200d0240688360048052212421422019091920a01021942400d8002424422004000c080405000864414a283081828802249228004901c004501e09464e86100a0020189210108650105500402401864a070400404010d242c01c180448ec1d00415c0740000284009008100022001002056c200062f2006098c8395500d814a645000bb40110900508101268401a061c11841c040911031f842dba0,
     none⟩,
   ⟨[(17, 2), (2, 4)], .all,
     none⟩,
   ⟨[(41, 1), (7, 1), (2, 4)], .all,
     none⟩,
   ⟨[(67, 1), (11, 1), (3, 1), (2, 1)], .bits 0x1048001208241249041200008209249041048000208249249041240008208249241041000208209249241040009208249249041200248209249241048001208249249041200048209249241049001208249249041240048209249249049001248249249241248049209249249049200248249249241248009209249249049240208249249241049009208249249241240249209249249049209248249249241248049209249249049201248249249241249049209249241049241248241249249249049249249249248249249249249249249209249249249249048249249249249249249249249249241049249209249249249249249249249,
     none⟩,
   ⟨[(47, 1), (13, 1), (2, 3)], .all,
     none⟩,
   ⟨[(23, 1), (2, 8)], .bits 0x1000048000000460400884040590004084008000009040000480224c04400e48c0800000010026100040000000000244000021410c05400000001030002080000df001008021440000a80008010040018080010d0045000020001708000000124058001010000400020804085040006150040801000100100920843009042003d40005004010846000026412400004480000a0c0402000008400e81442080e020c0940401024400044080001900204482000a00b000491a0402034201180b800806000008081030400028490080032a00020068090004440846824c2000232304038490110880a024020480001020201002080304831001880804,
     none⟩,
   ⟨[(29, 1), (11, 1), (3, 1), (2, 2)], .all,
     none⟩,
   ⟨[(11, 1), (7, 1), (2, 6)], .bits 0x2002a002040a10204081000402443050c1020c0800200481420c0c18216009002c0c3020208d02800a002060a10207481008508102040c9028c0800204083020408114150410280081024408010401914204081a22400301250890a040811b200c4020e081060448550140f9520409182047161a840a18294089020700783a41c1030408102104811e0e0818214a85490c08003c64890a0409c2605891722408102040890201185811008102540814004081a2140110304081024c08312800e502040a90304801000d8800245087020c0a0020412c42252811024085ea0c4a1820c1b3020c0859a940a100018a1106caa1020418102140010a0e,
     none⟩,
   ⟨[(53, 1), (5, 1), (2, 4)], .all,
     none⟩,
   ⟨[(43, 1), (3, 1), (2, 5)], .bits 0xd974900064934020924920004f3490002d92c82096cdb0105f7490102492c83012c9f0304d26d0282cb3c83032cdb4104966b0182592cc2412c9b41419a4b01c26b2dc3436ddf4360fa49a082492582412c9ec3a0b26922f069358241279e6331fa6d62b0692dc2c9649761b0b2eb7290cd259369349b4164b34df1d4492db2c82d9b63bc9b4963ba496eb24a2d93492cb34931be496c9acd2c9349341a49209249249a4924db6926926927ff6f6fb36d64dbed74bb4b66d269a4f,
     none⟩,
   ⟨[(67, 1), (11, 1), (2, 3)], .bits 0x80a000000000000010290001020200802808001000020000000000100001000000000240020a000040005080026000010201092100000000524000800000200000000000220048000002008000802008401040000200108000000802400100020001000820208010011002c0812808010001400080000010380800000012000801000062000210000200000080808828800002503100130800421001000524004280a0f81004018000021140800620880010a0200000003141001000000400400112820a00500000000000000004080800000000040e00200080408002101444040500000800600001030000010027080020500000202548000,
     none⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem range7Dense3_valid : range7Dense3.all (validBase 22000001 38000000 2001) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def range7Dense4 : List Base :=
  [⟨[(23, 1), (7, 2), (2, 2)], .all,
     none⟩,
   ⟨[(43, 1), (13, 1), (2, 3)], .all,
     none⟩,
   ⟨[(19, 1), (11, 1), (5, 1), (2, 2)], .all,
     none⟩,
   ⟨[(47, 1), (2, 7)], .bits 0x4000000100000200000a000100212004402000050000000080000000800280440000201000a040020000000001200000000000440000000002020001000000100060000300000400000000800000001001084008800410000800040000000000000000018000000008000020000100080040010100000100200200080000040842200000100000400010004000000800000240000014850001000008002800000061000120c002210200c0000800000400020000820010000004c9000000100014050000808088014000202010001140010008204000404200044900400a000000000000008400040004404000860200000e4401c0010000000,
     none⟩,
   ⟨[(41, 1), (3, 1), (2, 5)], .all,
     none⟩,
   ⟨[(13, 2), (2, 5)], .bits 0x32105008200110000000002000000080400010000c0008001800000408040024043008000820402008901000168400002000000102000028620301000080030022120000000201010008000122000100000000800096000060251008208000a412000001a0c00504020010000031050000100100040105000000100280014000004040000000040020a0010044006080200000800200208021c820010002001000000084050040010660640050005800004a600822000006400141041844811014a128a4002240184800040008000010208010828a260d080c00000000030210004858041106421823480442000002800a08450004010002402,
     none⟩,
   ⟨[(79, 1), (7, 1), (2, 3)], .all,
     none⟩,
   ⟨[(61, 1), (5, 1), (2, 4)], .bits 0x200802100400280210042008021004210800100400080210040108221004000800100421080210040008021004210802100400080210842008021404010802118421080210040108021084210802100481080210842108000004010842100c21080200040108421084210802000401084210842108020004010842108421080200042108421084210802008401084210842008020084210842108421080200842108c210842100021084210c4210840100021084210842148421000210846108421084214002108420004230842108021004a1084214842088421084310842108425086210842108421284210842108421080210842108421084,
     none⟩,
   ⟨[(83, 1), (3, 1), (2, 4)], .all,
     none⟩,
   ⟨[(19, 1), (17, 1), (2, 4)], .bits 0x14001010011014080300050103802000002000100408120014090201030000a9008024402030040006b8030001000380216001202190001800040508020300510029031120a8201224002400060005800182004200202070002c020404060203054082a82058240002500408001085110500014401c70132844304242090018700d9a172c0474101e0903018600e84032400050101c17460c02080d030382504050200c1800001c2c064203820000021000203c781c0d3d02174645c9499043d0726068ca2038792e2a4701e219aa41742050603af96ff0086804b52c8b0dcdade0c260687170ba027a597d150fcfff0dfdd0bd40c020b2f67a8c,
     none⟩,
   ⟨[(43, 1), (7, 1), (2, 4)], .bits 0x10408100000811600080034c080010c08980008811200088020c090000408100048009240080960409a00440812004801220008002040c00044081800400122408a0064408002040c10044003060418002440824254093001400126060840e040a24304081404ca0186050a502050f002460d0410d0010a0608582050a20240181010580502160850204a82620838103048e322068a58a008800a080810b042815a14aa1020c3c883020e30a2588352941ad06040a006e40814e05491920518504063cc42861e522558cd02848a5806d192db041850a240890a658c1ab4469522c46e103042c992852810b568db928518589852bfa69c9892e27,
     none⟩,
   ⟨[(97, 1), (2, 6)], .bits 0x404000008420100040000000000004000000080000100001000820000424800008010010000001000000000000250000022000000000004000000808001000080000000a00000000108200000000040000100022080000000028000000001400010000020040400000000000000400002004000000000000000000000000012001400000080222400034000200080040c0200000000040084008000080000000ac1280000208000400000400002000000008400000000800008200000010002001820100000000000008000400,
     none⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem range7Dense4_valid : range7Dense4.all (validBase 22000001 38000000 2001) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def range7Dense5 : List Base :=
  [⟨[(31, 1), (5, 1), (2, 5)], .bits 0x21000000000108021004010842008421000000002108000000210842108421084210840100000004210000000421084210840108401084211000000421000000942108001084210842108420000000842000001084210842308401004210802100000084000002108421084210842108c010842100001084000002108420000210842108c210842100011080000840108421084210842108420086210002108001084010842100420084210852108421000230800108421084000800108421084310842100421004210a021084010042108421084010842100421084210842108421084210842108421180210842108421084210840108421044,
     none⟩,
   ⟨[(19, 2), (2, 4)], .bits 0x800044000080010000080400002002000480000014a00009000800081008000020010000a020000000008000000000000008000036020000010201800202000004400000002040001000101200020010000020000001040840008000000004002060000040000000000200000000a1204100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004004000120200000001000800008000080480040000000000f00000000100200018218000000014000480000c00120000000000a80101001004000000000004003,
     none⟩,
   ⟨[(23, 1), (3, 1), (2, 6)], .bits 0x49008049009201200248240248049009201249201240248049008249009201240248041248049009201248209240248049009241049201240248049248249009201248209241248049009241049209240248049208249049201248249041248249009241248209241248049209249049209248249041248249049240248209241248249209241049209249249049208249049249248249041248249249241249209249249249208249049249249249041248249249249248209249249249249241049249249249249208249249249249249249249249249249049249249249249248249249249249209249248249249249249249249249249249,
     none⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem range7Dense5_valid : range7Dense5.all (validBase 22000001 38000000 2001) = true := by
  decide +kernel

private def range7Dense : List Base := range7Dense1 ++ range7Dense2 ++ range7Dense3 ++ range7Dense4 ++ range7Dense5

private theorem range7Dense_valid : range7Dense.all (validBase 22000001 38000000 2001) = true := by
  simp [range7Dense, range7Dense1_valid, range7Dense2_valid, range7Dense3_valid, range7Dense4_valid, range7Dense5_valid]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def range7Tail1 : List Base :=
  [⟨[(7, 1), (5, 1), (3, 1), (2, 5)], .all, none⟩,
   ⟨[(7, 2), (3, 2), (2, 3)], .all, none⟩,
   ⟨[(5, 2), (3, 2), (2, 4)], .all, none⟩,
   ⟨[(61, 1), (5, 1), (3, 1), (2, 2)], .all, none⟩,
   ⟨[(17, 1), (3, 3), (2, 3)], .all, none⟩,
   ⟨[(11, 1), (7, 1), (3, 1), (2, 4)], .all, none⟩,
   ⟨[(31, 1), (5, 1), (3, 1), (2, 3)], .all, none⟩,
   ⟨[(13, 1), (3, 2), (2, 5)], .all, none⟩,
   ⟨[(53, 1), (3, 2), (2, 3)], .all, none⟩,
   ⟨[(5, 1), (3, 1), (2, 8)], .all, none⟩,
   ⟨[(23, 1), (7, 1), (3, 1), (2, 3)], .all, none⟩,
   ⟨[(43, 1), (5, 1), (3, 2), (2, 1)], .all, none⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem range7Tail1_valid : range7Tail1.all (validBase 22000001 38000000 2001) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def range7Tail2 : List Base :=
  [⟨[(19, 1), (17, 1), (3, 1), (2, 2)], .all, none⟩,
   ⟨[(13, 1), (5, 2), (3, 1), (2, 2)], .all, none⟩,
   ⟨[(31, 1), (7, 1), (3, 2), (2, 1)], .all, none⟩,
   ⟨[(7, 2), (5, 1), (2, 4)], .all, none⟩,
   ⟨[(47, 1), (7, 1), (3, 1), (2, 2)], .all, none⟩,
   ⟨[(11, 1), (5, 1), (3, 2), (2, 3)], .all, none⟩,
   ⟨[(37, 1), (3, 3), (2, 2)], .all, none⟩,
   ⟨[(67, 1), (5, 1), (3, 1), (2, 2)], .all, none⟩,
   ⟨[(7, 1), (3, 2), (2, 6)], .all, none⟩,
   ⟨[(13, 2), (3, 1), (2, 3)], .all, none⟩,
   ⟨[(29, 1), (7, 1), (5, 1), (2, 2)], .all, none⟩,
   ⟨[(97, 1), (7, 1), (3, 1), (2, 1)], .all, none⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem range7Tail2_valid : range7Tail2.all (validBase 22000001 38000000 2001) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def range7Tail3 : List Base :=
  [⟨[(17, 1), (5, 1), (3, 1), (2, 4)], .all, none⟩,
   ⟨[(19, 1), (3, 3), (2, 3)], .all, none⟩,
   ⟨[(13, 1), (5, 1), (2, 6)], .all, none⟩,
   ⟨[(29, 1), (3, 2), (2, 4)], .all, none⟩,
   ⟨[(13, 1), (3, 4), (2, 2)], .all, none⟩,
   ⟨[(59, 1), (3, 2), (2, 3)], .all, none⟩,
   ⟨[(19, 1), (7, 1), (2, 5)], .all, none⟩,
   ⟨[(71, 1), (5, 1), (3, 1), (2, 2)], .all, none⟩,
   ⟨[(79, 1), (3, 3), (2, 1)], .all, none⟩,
   ⟨[(89, 1), (3, 1), (2, 4)], .all, none⟩,
   ⟨[(43, 1), (5, 2), (2, 2)], .all, none⟩,
   ⟨[(19, 2), (3, 1), (2, 2)], .all, none⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem range7Tail3_valid : range7Tail3.all (validBase 22000001 38000000 2001) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def range7Tail4 : List Base :=
  [⟨[(31, 1), (7, 1), (5, 1), (2, 2)], .all, none⟩,
   ⟨[(11, 2), (3, 2), (2, 2)], .all, none⟩,
   ⟨[(3, 7), (2, 1)], .all, none⟩,
   ⟨[(73, 1), (5, 1), (3, 1), (2, 2)], .all, none⟩,
   ⟨[(61, 1), (3, 2), (2, 3)], .all, none⟩,
   ⟨[(17, 1), (13, 1), (5, 1), (2, 2)], .all, none⟩,
   ⟨[(37, 1), (5, 1), (3, 1), (2, 3)], .all, none⟩,
   ⟨[(53, 1), (7, 1), (3, 1), (2, 2)], .all, none⟩,
   ⟨[(7, 1), (5, 1), (2, 7)], .all, none⟩,
   ⟨[(17, 1), (11, 1), (3, 1), (2, 3)], .all, none⟩,
   ⟨[(47, 1), (3, 1), (2, 5)], .all, none⟩,
   ⟨[(29, 1), (13, 1), (3, 1), (2, 2)], .all, none⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem range7Tail4_valid : range7Tail4.all (validBase 22000001 38000000 2001) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def range7Tail5 : List Base :=
  [⟨[(23, 1), (5, 2), (2, 3)], .all, none⟩,
   ⟨[(29, 1), (5, 1), (2, 5)], .all, none⟩,
   ⟨[(83, 1), (7, 1), (2, 3)], .all, none⟩,
   ⟨[(97, 1), (3, 1), (2, 4)], .all, none⟩,
   ⟨[(71, 1), (11, 1), (3, 1), (2, 1)], .all, none⟩,
   ⟨[(47, 1), (5, 2), (2, 2)], .all, none⟩,
   ⟨[(59, 1), (5, 1), (2, 4)], .all, none⟩,
   ⟨[(13, 2), (7, 1), (2, 2)], .all, none⟩,
   ⟨[(73, 1), (11, 1), (3, 1), (2, 1)], .all, none⟩,
   ⟨[(31, 1), (13, 1), (3, 1), (2, 2)], .all, none⟩,
   ⟨[(101, 1), (3, 1), (2, 4)], .all, none⟩,
   ⟨[(37, 1), (11, 1), (3, 1), (2, 2)], .all, none⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem range7Tail5_valid : range7Tail5.all (validBase 22000001 38000000 2001) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def range7Tail6 : List Base :=
  [⟨[(103, 1), (3, 1), (2, 4)], .all, none⟩,
   ⟨[(89, 1), (7, 1), (2, 3)], .all, none⟩,
   ⟨[(19, 1), (11, 1), (3, 1), (2, 3)], .all, none⟩,
   ⟨[(23, 1), (11, 1), (5, 1), (2, 2)], .all, none⟩,
   ⟨[(53, 1), (3, 1), (2, 5)], .all, none⟩,
   ⟨[(5, 1), (2, 10)], .all, none⟩,
   ⟨[(107, 1), (3, 1), (2, 4)], .all, none⟩,
   ⟨[(23, 1), (7, 1), (2, 5)], .all, none⟩,
   ⟨[(79, 1), (11, 1), (3, 1), (2, 1)], .all, none⟩,
   ⟨[(109, 1), (3, 1), (2, 4)], .all, none⟩,
   ⟨[(17, 1), (11, 1), (7, 1), (2, 2)], .all, none⟩,
   ⟨[(47, 1), (7, 1), (2, 4)], .all, none⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem range7Tail6_valid : range7Tail6.all (validBase 22000001 38000000 2001) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def range7Tail7 : List Base :=
  [⟨[(67, 1), (5, 1), (2, 4)], .all, none⟩,
   ⟨[(113, 1), (3, 1), (2, 4)], .all, none⟩,
   ⟨[(97, 1), (7, 1), (2, 3)], .all, none⟩,
   ⟨[(17, 1), (5, 1), (2, 6)], .all, none⟩,
   ⟨[(7, 3), (2, 4)], .all, none⟩,
   ⟨[(53, 1), (13, 1), (2, 3)], .all, none⟩,
   ⟨[(101, 1), (7, 1), (2, 3)], .all, none⟩,
   ⟨[(71, 1), (5, 1), (2, 4)], .all, none⟩,
   ⟨[(17, 2), (5, 1), (2, 2)], .all, none⟩,
   ⟨[(13, 1), (7, 1), (2, 6)], .all, none⟩,
   ⟨[(73, 1), (5, 1), (2, 4)], .all, none⟩,
   ⟨[(17, 1), (11, 1), (2, 5)], .all, none⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem range7Tail7_valid : range7Tail7.all (validBase 22000001 38000000 2001) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def range7Tail8 : List Base :=
  [⟨[(107, 1), (7, 1), (2, 3)], .all, none⟩,
   ⟨[(29, 1), (13, 1), (2, 4)], .all, none⟩,
   ⟨[(59, 1), (13, 1), (2, 3)], .all, none⟩,
   ⟨[(71, 1), (11, 1), (2, 3)], .all, none⟩,
   ⟨[(23, 1), (17, 1), (2, 4)], .all, none⟩,
   ⟨[(61, 1), (13, 1), (2, 3)], .all, none⟩,
   ⟨[(73, 1), (11, 1), (2, 3)], .all, none⟩,
   ⟨[(31, 1), (13, 1), (2, 4)], .all, none⟩,
   ⟨[(101, 1), (2, 6)], .all, none⟩,
   ⟨[(37, 1), (11, 1), (2, 4)], .all, none⟩,
   ⟨[(41, 1), (5, 1), (2, 5)], .all, none⟩,
   ⟨[(103, 1), (2, 6)], .all, none⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem range7Tail8_valid : range7Tail8.all (validBase 22000001 38000000 2001) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def range7Tail9 : List Base :=
  [⟨[(13, 1), (2, 9)], .all, none⟩,
   ⟨[(19, 1), (11, 1), (2, 5)], .all, none⟩,
   ⟨[(53, 1), (2, 7)], .all, none⟩,
   ⟨[(107, 1), (2, 6)], .all, none⟩,
   ⟨[(79, 1), (11, 1), (2, 3)], .all, none⟩,
   ⟨[(109, 1), (2, 6)], .all, none⟩,
   ⟨[(23, 1), (19, 1), (2, 4)], .all, none⟩,
   ⟨[(41, 1), (11, 1), (2, 4)], .all, none⟩,
   ⟨[(113, 1), (2, 6)], .all, none⟩,
   ⟨[(83, 1), (11, 1), (2, 3)], .all, none⟩,
   ⟨[(29, 1), (2, 8)], .all, none⟩,
   ⟨[(59, 1), (2, 7)], .all, none⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem range7Tail9_valid : range7Tail9.all (validBase 22000001 38000000 2001) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def range7Tail10 : List Base :=
  [⟨[(43, 1), (11, 1), (2, 4)], .all, none⟩,
   ⟨[(11, 2), (2, 6)], .all, none⟩,
   ⟨[(89, 1), (11, 1), (2, 3)], .all, none⟩,
   ⟨[(31, 1), (2, 8)], .all, none⟩,
   ⟨[(127, 1), (2, 6)], .all, none⟩,
   ⟨[(101, 1), (11, 1), (2, 3)], .all, none⟩,
   ⟨[(113, 1), (11, 1), (2, 3)], .all, none⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem range7Tail10_valid : range7Tail10.all (validBase 22000001 38000000 2001) = true := by
  decide +kernel

private def range7Tail : List Base := range7Tail1 ++ range7Tail2 ++ range7Tail3 ++ range7Tail4 ++ range7Tail5 ++ range7Tail6 ++ range7Tail7 ++ range7Tail8 ++ range7Tail9 ++ range7Tail10

private theorem range7Tail_valid : range7Tail.all (validBase 22000001 38000000 2001) = true := by
  simp [range7Tail, range7Tail1_valid, range7Tail2_valid, range7Tail3_valid, range7Tail4_valid, range7Tail5_valid, range7Tail6_valid, range7Tail7_valid, range7Tail8_valid, range7Tail9_valid, range7Tail10_valid]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def range7Sparse1 : List SparseBlock :=
  [(0, [4496376321]),
   (16384, [3401654769, 15485637850]),
   (32768, [2599526427, 14779884955]),
   (49152, [4206044771, 10912670720]),
   (98304, [6120640724, 10129385354, 11545019382]),
   (131072, [3994046860, 7640109629, 10055188503, 13798618123]),
   (147456, [15629214239]),
   (163840, [3000345156, 9005422457, 14010405516]),
   (180224, [6645101708, 10174600880, 12128899387]),
   (196608, [2781938255, 6137696967]),
   (229376, [10829025899]),
   (245760, [3720378082]),
   (262144, [7782831229]),
   (278528, [4336177296, 7610790597, 8460288594, 12049327259]),
   (294912, [15157192048, 16861398369]),
   (311296, [11723458242, 16012018222]),
   (327680, [8799908457]),
   (344064, [4501796388, 6593770049]),
   (360448, [12393427731, 17079309466]),
   (409600, [10430407763, 11499934608, 13182899618]),
   (442368, [12403872151, 15464776290]),
   (458752, [4636057735, 9059726458, 10880414954, 14078211510, 16706130290]),
   (475136, [2895384703, 4047691977, 7357890876]),
   (491520, [7054835809, 10473263593]),
   (507904, [9614409900, 15067365900, 16932628114]),
   (524288, [5445260124]),
   (540672, [277073978, 9863083253, 10741646898, 12709008202, 14621549905]),
   (606208, [2805299144, 4721947851, 7706252951]),
   (622592, [6821093823]),
   (638976, [15716255426]),
   (655360, [559243460, 9601848503]),
   (671744, [10287687128, 15554617878]),
   (688128, [9406083222]),
   (704512, [4755400208, 6993142471, 10298271063]),
   (720896, [9533895730, 11467485946]),
   (753664, [9301065773, 15274947531]),
   (786432, [9578942491, 13080285510]),
   (802816, [6532994078, 6554908611, 6866216617, 16876966848]),
   (835584, [3243353316]),
   (851968, [556103622, 3366119110]),
   (868352, [4954592439, 12735221967, 14188658888]),
   (884736, [3234878772]),
   (901120, [1334871116]),
   (917504, [2351269654]),
   (933888, [13347631836]),
   (950272, [12557776465]),
   (966656, [15535739642]),
   (983040, [16039049089, 16235226739]),
   (999424, [6353663059]),
   (1015808, [3743434662, 6868422766, 8067052407, 16890753817]),
   (1032192, [1787113578, 3042312420]),
   (1048576, [1069692233, 9065062647]),
   (1064960, [8222020079]),
   (1081344, [12278125479]),
   (1097728, [12368312184, 13635905305, 14093005721]),
   (1114112, [1335951573, 5191624208, 7661171509]),
   (1130496, [783410067, 7823763095]),
   (1179648, [4413678735]),
   (1196032, [2979070591, 8115269960, 9370456170]),
   (1245184, [14985397192]),
   (1261568, [1787945599, 5500121703, 6396654345, 11549238510, 15201403263]),
   (1294336, [10669487704, 16819409962]),
   (1310720, [8768459014]),
   (1327104, [10335888652]),
   (1359872, [16918976331]),
   (1376256, [5952901735, 8605737856, 9223480866, 9962722452, 15357702966]),
   (1392640, [9464845413]),
   (1409024, [7311978948, 10678912725, 12300985491, 14153937933]),
   (1441792, [2298696450]),
   (1458176, [3876927119]),
   (1507328, [2433054122]),
   (1523712, [3869512582, 17155769404]),
   (1540096, [9999479881]),
   (1556480, [8809469455]),
   (1589248, [4189267395, 6529623392, 10952679671, 16703035231]),
   (1605632, [2857636932]),
   (1622016, [4951500662, 8468566713]),
   (1638400, [9379730396, 12758247248]),
   (1654784, [270533590, 5179310291]),
   (1671168, [10856298319]),
   (1687552, [1568794097]),
   (1703936, [268637242, 7104443152]),
   (1720320, [1211246387, 7468216422]),
   (1736704, [2330301022]),
   (1753088, [13625493238]),
   (1769472, [5483210020]),
   (1785856, [12163822362]),
   (1802240, [10998654012]),
   (1818624, [7311099545, 17021736764]),
   (1835008, [235176833, 5376059147]),
   (1851392, [1457583997]),
   (1867776, [1344410230]),
   (1884160, [13774472353, 15341737547]),
   (1900544, [668312132]),
   (1916928, [5618627950]),
   (1933312, [2012342144, 6363944055, 12922786089]),
   (1949696, [6748893506, 14839673354]),
   (1966080, [11844833370]),
   (1982464, [9027568175, 13890819387]),
   (1998848, [1188172916, 1382421166, 4958822492, 9885066592, 11990681115]),
   (2015232, [2523320845, 13180823221]),
   (2031616, [6611521804]),
   (2064384, [8414930591, 16244746018]),
   (2080768, [1093914675, 15321899954, 15325364432]),
   (2097152, [6476215265]),
   (2113536, [9379533327]),
   (2129920, [6266521394, 8830177892]),
   (2146304, [7176745753]),
   (2162688, [5986523015, 10753357243]),
   (2179072, [964956362]),
   (2195456, [262534758, 16337228121]),
   (2228224, [3239515132]),
   (2244608, [2853188764]),
   (2277376, [9050272611]),
   (2293760, [2845061724]),
   (2310144, [9607423845]),
   (2342912, [11571242792]),
   (2408448, [5118296124, 9604130315]),
   (2424832, [11289243678]),
   (2441216, [5500097943, 10649444674]),
   (2457600, [4045612950, 13979873657, 13980713191]),
   (2506752, [623276325, 9005180738, 13684097766]),
   (2555904, [5606765624]),
   (2572288, [6821142808, 16451376511, 16785662738]),
   (2588672, [13389713548]),
   (2605056, [3476411619, 14088744962]),
   (2621440, [6797137349, 8269484190]),
   (2637824, [9200240173]),
   (2670592, [1169486376, 11572311490, 12163789082, 14036422998]),
   (2703360, [12432319130]),
   (2719744, [390312809]),
   (2736128, [1519424575, 11134120038, 16859383581]),
   (2768896, [3925021696]),
   (2785280, [2895393407, 10913981738]),
   (2801664, [10821501498, 14011197046]),
   (2818048, [6268744150, 8068874459]),
   (2850816, [3318866727, 4640155471, 10640035939, 15289331904, 15898886741]),
   (2867200, [7102129495, 11673014434]),
   (2883584, [12354642109]),
   (2916352, [16269849401]),
   (2932736, [16274276986]),
   (2965504, [1119036851, 6860199581, 14674022661]),
   (2981888, [528520970, 6704854269, 9746739992, 10643474061])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem range7Sparse1_valid :
    range7Sparse1.all (sparseValid 22000001 0 range7Tail) = true := by
  decide +kernel

private def range7Extra1 : List Exception := []

private theorem range7Extra1_valid : range7Extra1.all (validException 22000001) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem range7Covered1 :
    Covered 22000001 0 3000000 2001 range7Dense range7Sparse1 range7Extra1 := by
  unfold Covered
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def range7Sparse2 : List SparseBlock :=
  [(16384, [13585412162, 15586375514]),
   (32768, [8960471308, 10000279500]),
   (49152, [15684740525]),
   (65536, [562237642, 6548607287]),
   (114688, [7948623874, 15898547157]),
   (131072, [16128221447]),
   (163840, [11735769610]),
   (180224, [11700160421, 12367197093]),
   (196608, [15150190593]),
   (212992, [7703217590, 15246561977]),
   (229376, [1857286856, 2766340110, 14383694039, 16879116783]),
   (245760, [11579676264]),
   (278528, [9492947028, 13692399898]),
   (294912, [2112042430]),
   (311296, [2204382061, 4431484502]),
   (360448, [991090095, 1965094166, 2260869929, 6174266273, 8257672056, 10116796986, 16173253249]),
   (376832, [7299543916, 7620064856, 9794883815, 16500515658]),
   (393216, [5416026528]),
   (425984, [1439024729, 4764943890]),
   (442368, [7526782613, 13498443068]),
   (458752, [14359405853]),
   (475136, [8353214901]),
   (491520, [7773300580, 11544929942]),
   (507904, [9067110672]),
   (524288, [2184553496]),
   (540672, [6181614440, 7675799466]),
   (557056, [16082016108]),
   (589824, [2488492324, 12816036542]),
   (606208, [14900470742]),
   (622592, [6642061790, 14542774735]),
   (638976, [12087079272]),
   (655360, [8164233638]),
   (671744, [13244704288]),
   (688128, [14615343813]),
   (704512, [5299818925, 11386855843]),
   (720896, [8556483722]),
   (737280, [9492775367]),
   (753664, [3579048943]),
   (770048, [12200539987, 12691330288, 13266674697]),
   (786432, [6280131223]),
   (802816, [2065819141, 5038532292, 8330953404, 14797639809]),
   (819200, [14445298497]),
   (868352, [16593732380]),
   (884736, [4687259437, 9014682375, 17125721090]),
   (901120, [6675370365, 16791246132]),
   (917504, [1457628510]),
   (933888, [582337704]),
   (966656, [4383405145]),
   (983040, [2236989924, 7808144334]),
   (999424, [13661071049]),
   (1015808, [7013217857, 15248532782]),
   (1064960, [42050577, 12725896874]),
   (1081344, [13721756581, 14520881329]),
   (1114112, [89351831, 7239595778, 10385302986, 11341856897]),
   (1130496, [1824839362, 1846744012]),
   (1196032, [1990338333, 10789180172, 16961852721]),
   (1212416, [1758492551, 16387285257]),
   (1228800, [7914858242, 8405755354]),
   (1245184, [164757568, 9136243775]),
   (1261568, [5325748176, 7796438184, 12203668461]),
   (1277952, [7314077000, 11362759305]),
   (1294336, [6384977148]),
   (1310720, [1712702255, 9092453627]),
   (1327104, [10997789809]),
   (1359872, [5962327694, 7037014480]),
   (1392640, [10131543933, 10880376970]),
   (1409024, [14479860092]),
   (1425408, [1881252502, 6703923807]),
   (1441792, [1110585539, 11834372390]),
   (1458176, [3848564878, 10423162329]),
   (1474560, [434308766, 4659073971]),
   (1490944, [3087025098, 6033641862]),
   (1507328, [847652522, 9809835112]),
   (1523712, [5207339821]),
   (1540096, [1452660668]),
   (1556480, [16180596784]),
   (1572864, [4589921231, 10834235426]),
   (1638400, [4642248403, 10833195272, 12444574074]),
   (1654784, [4023402900, 14374082114, 16910575296]),
   (1671168, [5209695290]),
   (1687552, [16259658998]),
   (1703936, [1221968711, 11272443230]),
   (1720320, [3520327727]),
   (1753088, [12200305176]),
   (1802240, [5249307197, 11514770119]),
   (1818624, [4696695040, 6206879147]),
   (1835008, [11133853725]),
   (1851392, [775172280, 6160651672]),
   (1867776, [2513806996, 4776452435, 6496202915, 12087170635]),
   (1884160, [6576731489, 10219738181, 11424375155]),
   (1900544, [6928245312, 10221826825]),
   (1933312, [111167142, 392524381]),
   (1949696, [1334977527]),
   (1966080, [6864267174, 9729917952, 14917424613, 15414208185]),
   (1982464, [401805499, 1981142764, 10241648128, 11064608449, 14414807347, 14903632279]),
   (2015232, [8834425084]),
   (2031616, [5290514071, 5990552591, 15482476311]),
   (2064384, [8801997061, 16037356925]),
   (2080768, [8429724875, 14155051795]),
   (2097152, [130393602]),
   (2113536, [10330845977]),
   (2129920, [4233367684]),
   (2162688, [15769735355]),
   (2179072, [13805957981]),
   (2195456, [5411902847, 16003737309]),
   (2211840, [3020005377, 4967400111, 6339826078, 8806015894, 12243493538]),
   (2244608, [2250384045]),
   (2260992, [10280530210]),
   (2293760, [1788022847, 13392672217]),
   (2310144, [4338336124, 9053766805]),
   (2359296, [7489033981, 10205156201, 16921229231]),
   (2375680, [4322231334, 15422804594, 15539049347]),
   (2408448, [1567757227, 1819297616]),
   (2424832, [9801236739]),
   (2441216, [2926834696, 5512614975, 16227119128]),
   (2457600, [7600328769]),
   (2490368, [6068119027, 9146871835, 15654299052]),
   (2539520, [10973488895]),
   (2555904, [9173320697, 14077273799]),
   (2654208, [6590525980]),
   (2670592, [1111529106, 6778311674, 9710073065, 16095909677]),
   (2686976, [5858750616, 7786926757, 15698339379]),
   (2736128, [6232937905]),
   (2818048, [15646000383]),
   (2834432, [8274601128]),
   (2867200, [268470113]),
   (2883584, [10775364162]),
   (2899968, [4309853949, 10157777872, 13797545069, 16995338017]),
   (2916352, [1185072646]),
   (2932736, [6595785997, 11948814947, 12829451880]),
   (2949120, [3215348198, 4690661759]),
   (2965504, [16178716804]),
   (2981888, [2121650891, 8167466932, 16220680559])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem range7Sparse2_valid :
    range7Sparse2.all (sparseValid 22000001 3000000 range7Tail) = true := by
  decide +kernel

private def range7Extra2 : List Exception := []

private theorem range7Extra2_valid : range7Extra2.all (validException 22000001) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem range7Covered2 :
    Covered 22000001 3000000 3000000 2001 range7Dense range7Sparse2 range7Extra2 := by
  unfold Covered
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def range7Sparse3 : List SparseBlock :=
  [(0, [5388771683]),
   (32768, [589406469, 2936353825, 5578741546, 13710255320]),
   (65536, [3818124116]),
   (81920, [7085486852, 8060467024, 13587571517]),
   (114688, [13802809256, 14384572253]),
   (163840, [12899804893]),
   (196608, [3961730053, 15959535730]),
   (229376, [7101314153]),
   (262144, [9615639158, 11035423161, 16995615962]),
   (327680, [142812298, 4174532615]),
   (360448, [1644549946]),
   (376832, [10636878522, 13911565923, 14959395685]),
   (393216, [4212519631, 6115546394, 9182655383]),
   (442368, [2277598985]),
   (458752, [4944237971]),
   (475136, [1531135113, 11785143323, 13077962954, 13502919540, 14126450401]),
   (491520, [4681892716]),
   (507904, [2755692137]),
   (524288, [5704610625, 13705167490]),
   (573440, [17142510178]),
   (589824, [3134382983, 11359483548]),
   (606208, [16262546775]),
   (622592, [1731568067]),
   (638976, [6181770864, 9846419934, 11088979435]),
   (655360, [8465318956, 8747479702]),
   (671744, [3883135008]),
   (688128, [12476183286]),
   (704512, [2280031038, 2386682985]),
   (720896, [15865345813]),
   (737280, [5269234135, 15728840945]),
   (753664, [182482654, 3267469378, 13302452742]),
   (770048, [8803185640, 13958865114]),
   (802816, [11393127948]),
   (819200, [8919439078]),
   (835584, [54662194]),
   (868352, [8875574170, 9086017823, 9856910289]),
   (901120, [587423777]),
   (917504, [15468974874]),
   (933888, [953356980]),
   (966656, [2168652201]),
   (983040, [5889143009, 8641718124, 9236235562]),
   (999424, [430133797, 7316304588]),
   (1015808, [2511802803, 7837315614]),
   (1032192, [9704773451, 12702832182, 14191461357, 15319896246]),
   (1064960, [10174539168]),
   (1081344, [11164395168]),
   (1097728, [823510316, 5230547865]),
   (1114112, [665211110, 1149621194, 5044818376]),
   (1130496, [10497560648]),
   (1146880, [5655347727, 7482996065]),
   (1163264, [249668446, 894636644, 13748077595]),
   (1196032, [2777712380, 8864691853]),
   (1212416, [7057039733, 14745477597]),
   (1245184, [3616962236, 14321709318]),
   (1261568, [2712863843, 15412221670]),
   (1277952, [10963129552, 15273702477]),
   (1294336, [914633322, 2286265186, 7077974526, 11210621315, 14350139671]),
   (1327104, [9890420202]),
   (1343488, [2257899807, 5870064189, 8945598504, 9678734238, 15705948453]),
   (1359872, [1168483125, 3905237497, 4691699205, 14663643594]),
   (1376256, [9506648141]),
   (1458176, [42324746, 1486038908, 13999796816, 16086364727]),
   (1474560, [14539866453]),
   (1490944, [4243722432, 4598207884, 6710027584]),
   (1523712, [6172980304]),
   (1540096, [1166406602, 16740893031]),
   (1556480, [5846865633, 7772115721, 8082776777]),
   (1589248, [10225910186]),
   (1605632, [4405445244]),
   (1654784, [5361636060, 8329918058, 15160512614]),
   (1671168, [5225468715, 7768094250]),
   (1687552, [4403220832, 13737607228]),
   (1703936, [8637207716, 13471330523, 14902649898]),
   (1720320, [14141231710, 16622285322]),
   (1736704, [1864636165]),
   (1753088, [1523704244, 13414639404]),
   (1769472, [13756392576]),
   (1785856, [14036252286]),
   (1802240, [8636478329, 14484370724]),
   (1818624, [16553038165]),
   (1851392, [235110646, 10830844047, 15261225109]),
   (1884160, [2657232638, 12308555477, 14576613095]),
   (1900544, [1454757352]),
   (1933312, [15040848050]),
   (1949696, [120996051, 1814172758, 8493600937, 11039470682]),
   (1966080, [9849655308, 10838200506]),
   (1998848, [5709570932, 7522685230, 11820749580]),
   (2015232, [13747089445]),
   (2031616, [971276990, 2700104704, 16212256452]),
   (2048000, [7804585768]),
   (2064384, [10573049928]),
   (2080768, [6955435220]),
   (2097152, [8419358055, 8472600858, 9437185642, 14998934442]),
   (2113536, [7038252337, 8385492583, 9034798378]),
   (2146304, [6053651764, 14286197745]),
   (2179072, [987066551]),
   (2211840, [405999683, 2378528658, 7122187202, 11394236645, 12082967912, 13876176476, 16757666196]),
   (2228224, [3604275860, 15123869923]),
   (2244608, [3474329964]),
   (2260992, [48423773, 7595906937]),
   (2293760, [16145127108]),
   (2310144, [1208357562, 3845264056, 15212963714]),
   (2326528, [4171449154]),
   (2375680, [11541026430]),
   (2408448, [5194003231, 5524268057, 9654302315, 11466621451]),
   (2424832, [4785730633, 9040151687, 11352290118]),
   (2457600, [3174262403, 3489748801, 8537728958]),
   (2490368, [1766060514, 8937116003, 13981004247]),
   (2506752, [1488339507, 11302723891]),
   (2523136, [12446721661]),
   (2555904, [13886293000]),
   (2572288, [15186830056]),
   (2605056, [604180737]),
   (2621440, [3135383502]),
   (2637824, [7994745834, 8387811179, 10791003800]),
   (2654208, [10297247049, 13275349961]),
   (2670592, [16165254154]),
   (2719744, [327243153, 10131796733]),
   (2736128, [3684918965, 5110051900, 12866033358, 14543872861]),
   (2752512, [7218431298, 7879074526]),
   (2785280, [13134823965]),
   (2801664, [14008307963]),
   (2818048, [449877300, 5293635249]),
   (2850816, [16977790235]),
   (2867200, [6838190812, 14180119848]),
   (2883584, [6201594357]),
   (2916352, [3550859686]),
   (2932736, [8274420824, 13568697986]),
   (2949120, [1422247353]),
   (2965504, [13176545518]),
   (2981888, [5619615008, 8561710532])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem range7Sparse3_valid :
    range7Sparse3.all (sparseValid 22000001 6000000 range7Tail) = true := by
  decide +kernel

private def range7Extra3 : List Exception := []

private theorem range7Extra3_valid : range7Extra3.all (validException 22000001) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem range7Covered3 :
    Covered 22000001 6000000 3000000 2001 range7Dense range7Sparse3 range7Extra3 := by
  unfold Covered
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def range7Sparse4 : List SparseBlock :=
  [(0, [433080164]),
   (16384, [15502213690]),
   (32768, [1306722493, 7931651865, 11361509976]),
   (49152, [12651071052]),
   (65536, [11764114979]),
   (81920, [10313982009]),
   (114688, [8351155618, 13308727794]),
   (131072, [9517192521, 16755516024]),
   (147456, [5885764743, 10189287524, 12323054570]),
   (163840, [15123968315]),
   (180224, [630302623, 3405108059]),
   (196608, [8619692578]),
   (212992, [5063876932, 14737028045, 16558289451]),
   (229376, [13757543858, 14724256446]),
   (245760, [3886052582]),
   (262144, [8461210740, 8974009022, 14063818642]),
   (294912, [101725300]),
   (311296, [5906691372, 8126599182]),
   (344064, [8639464864]),
   (360448, [8288146625]),
   (376832, [13959701836, 15198450430]),
   (409600, [5104836793, 6891509369, 12456216112, 16699827678]),
   (425984, [10577757, 6299136592, 6909383911, 14519776600]),
   (442368, [3400909715]),
   (475136, [7267939296, 8033178932]),
   (491520, [3542450757]),
   (524288, [10901057666]),
   (540672, [15319963077]),
   (557056, [90379022, 2597573527, 2802230490, 10572149733]),
   (573440, [1117987798]),
   (589824, [13268886829]),
   (606208, [5321881192, 8266199336, 9531586021, 13220733994]),
   (638976, [2810373578, 10349696350, 12951257915]),
   (655360, [9456271909, 13629761421]),
   (671744, [9728021095]),
   (688128, [9311478433]),
   (737280, [7141994880]),
   (753664, [9178408364, 12050613417, 16257266849, 16690500871]),
   (770048, [4241805716, 16544638229]),
   (802816, [7476553622]),
   (835584, [2582901528]),
   (851968, [11951718941, 15262340243]),
   (868352, [6117527765, 9347384133]),
   (884736, [13681111376]),
   (901120, [1576039936, 11550282019]),
   (917504, [705914284]),
   (933888, [8651142502]),
   (966656, [7856321769]),
   (983040, [825357320, 2488394500, 3551851763, 5706609717, 11199975580, 12013794927]),
   (999424, [11034432200, 11290170328, 14892159957]),
   (1015808, [680748380]),
   (1032192, [814945471]),
   (1048576, [4900136831]),
   (1064960, [5931127242]),
   (1081344, [11484025674, 15964766623]),
   (1097728, [2950000740]),
   (1114112, [10906313116, 13512319837, 15987778835]),
   (1130496, [3617878662]),
   (1179648, [3256234927, 13278475360]),
   (1196032, [672387452]),
   (1228800, [2711921573, 6979356417, 10529027100, 15122698510, 15965705638]),
   (1245184, [2028348061]),
   (1261568, [9778352487, 10002404600]),
   (1277952, [8896344065]),
   (1294336, [3295891616]),
   (1310720, [6439380004, 6534992369]),
   (1327104, [4369540272]),
   (1343488, [4755670955]),
   (1359872, [12594466888]),
   (1376256, [5578458321, 6354747897, 9280948003, 16181850409]),
   (1392640, [2629075571, 6378611587, 14456825715]),
   (1409024, [15097598269, 16108369453]),
   (1458176, [11137034004, 12873728452]),
   (1474560, [5385827489, 13077168555]),
   (1490944, [13456635428, 14982312378]),
   (1507328, [878994397]),
   (1540096, [562217802, 12202415223]),
   (1589248, [2421342980, 9546532353]),
   (1638400, [4925362783, 16228849188]),
   (1687552, [11261039384, 15056536592]),
   (1720320, [5218985388, 13300278457]),
   (1736704, [2924868420, 14776563394]),
   (1769472, [3254853738, 11696197797, 13652754649, 16142905496]),
   (1785856, [4519769294, 11494556014, 14680270657]),
   (1802240, [2634223898]),
   (1818624, [5656430037]),
   (1835008, [3935449148, 8801038719]),
   (1867776, [878055543, 5039658222, 10522861848, 12992246062, 13156504227]),
   (1884160, [751178754, 9942888646, 10801656020]),
   (1900544, [4534359657, 16645477878]),
   (1916928, [11811231578]),
   (1949696, [6115329361, 13081433352]),
   (1966080, [2836412031, 10321474584]),
   (1982464, [8244029165, 12933210477]),
   (1998848, [10536432186]),
   (2015232, [12776936476, 13197398214]),
   (2031616, [12119638510]),
   (2048000, [12072465884]),
   (2064384, [915515071, 3891467136, 14307124226]),
   (2080768, [4595926891, 8848240989, 15732872930]),
   (2097152, [12746506898, 13546923200]),
   (2113536, [16882107417]),
   (2244608, [1990218022, 3603047890, 5424407895, 15616746359]),
   (2260992, [4236285546, 15751710301]),
   (2310144, [2885715834]),
   (2326528, [1660170592, 3972211705, 9952252408, 11770623535, 15114322342]),
   (2342912, [9067177360]),
   (2359296, [7719964790, 10890776773, 15414318962]),
   (2375680, [13308794674]),
   (2392064, [4109596579]),
   (2408448, [2328241474, 8887043080, 15335699596]),
   (2424832, [14212420325]),
   (2441216, [6076642003, 11101279352, 12090205702]),
   (2457600, [12169859421]),
   (2473984, [12931396185]),
   (2490368, [1628623631, 11020808670, 15538163765, 17058255001]),
   (2506752, [2989625347, 15471126117, 15640835282]),
   (2539520, [14508131874]),
   (2572288, [11606983943]),
   (2605056, [6996530282]),
   (2621440, [9061996133, 9418311054, 12022015655]),
   (2637824, [6576820722, 9960826056]),
   (2654208, [14008222043]),
   (2670592, [12541169866]),
   (2686976, [13581525354]),
   (2719744, [9895789780, 12459483957]),
   (2736128, [240513655, 5518943267, 9812849181]),
   (2752512, [5961414215, 7993492059, 11177087315]),
   (2768896, [3409187608, 8071246687]),
   (2801664, [4313052308]),
   (2834432, [3367101203, 8809464463]),
   (2850816, [1956845237, 7037289360, 9071232168, 12482449409]),
   (2867200, [12066087960, 14189589697]),
   (2883584, [5690627475, 15177119622]),
   (2899968, [13696696766]),
   (2916352, [2282891100, 3428172804, 7653577016]),
   (2965504, [11770462268])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem range7Sparse4_valid :
    range7Sparse4.all (sparseValid 22000001 9000000 range7Tail) = true := by
  decide +kernel

private def range7Extra4 : List Exception := []

private theorem range7Extra4_valid : range7Extra4.all (validException 22000001) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem range7Covered4 :
    Covered 22000001 9000000 3000000 2001 range7Dense range7Sparse4 range7Extra4 := by
  unfold Covered
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def range7Sparse5 : List SparseBlock :=
  [(0, [3615564361]),
   (16384, [1713496677, 13681858314, 14689707855]),
   (32768, [318968225, 6227599512, 12688085305]),
   (49152, [6570411926]),
   (98304, [8726626326, 11592224963]),
   (131072, [4761617812]),
   (163840, [7133810936, 12078654464]),
   (196608, [2324833532]),
   (212992, [14705522609, 16228077785]),
   (245760, [3294004279, 9182638532, 14357362617]),
   (262144, [1685402992]),
   (294912, [567310100]),
   (311296, [12532770010]),
   (344064, [2243355528]),
   (376832, [13238568044]),
   (409600, [55699300, 1930744239, 14416250441]),
   (442368, [1875060601]),
   (475136, [2820691525]),
   (491520, [7153586798, 12636772024, 16354908084]),
   (524288, [9162490933, 11967779908, 12014707109]),
   (540672, [8043983712, 13364201311]),
   (557056, [2622710647, 8090132568]),
   (589824, [1806005622, 4360180094, 17037521233]),
   (606208, [962864205]),
   (622592, [2877428849, 6459494817]),
   (638976, [9402971120, 16106467969]),
   (655360, [7605527764]),
   (671744, [3129037793]),
   (688128, [8592045694]),
   (704512, [8405594817]),
   (720896, [507651946, 3247808575, 5868099298]),
   (737280, [1670730431]),
   (753664, [13083218964]),
   (770048, [10722058252]),
   (802816, [10383377246, 16098895708]),
   (819200, [14651937716]),
   (835584, [4759828104, 4819472530]),
   (851968, [4088722280, 9920774404, 14012195171]),
   (868352, [4238542054, 5295695061, 5735933661]),
   (884736, [10465944359]),
   (901120, [9506477397, 14199042295]),
   (917504, [8019730714]),
   (933888, [4989552206]),
   (950272, [5972812282, 12042061729]),
   (966656, [17029300826]),
   (983040, [8030012645, 16820458895]),
   (999424, [13812200825, 15982777173]),
   (1015808, [765801446, 11716080068]),
   (1048576, [1966100675, 6523413767]),
   (1097728, [15181475918]),
   (1130496, [204829555, 4451495959, 13901439039]),
   (1146880, [2934284941, 4526031842, 14476674878]),
   (1163264, [3386126548, 11316588737]),
   (1179648, [16027824804]),
   (1196032, [13161054832, 16432358032]),
   (1212416, [1196692503, 2094244596]),
   (1245184, [8078324822, 14950703621]),
   (1261568, [8183235297]),
   (1277952, [11312234857]),
   (1310720, [4034131507]),
   (1327104, [14420321658, 15349056670, 16166305996]),
   (1343488, [4873803466]),
   (1359872, [3886146581, 8252494461, 10284574218, 16217482422]),
   (1376256, [4680983041, 7420978580]),
   (1392640, [8065025128, 15469766604]),
   (1409024, [6242340956]),
   (1425408, [4800759254]),
   (1474560, [138670642, 13838315727, 16034050995]),
   (1490944, [5811238413]),
   (1507328, [3699406442, 11621687480, 14416009058]),
   (1523712, [2265995052]),
   (1540096, [10100266913, 13145170097]),
   (1556480, [2989858888]),
   (1572864, [5766370664]),
   (1589248, [1623340370, 15913252081]),
   (1605632, [11019519492]),
   (1622016, [4049753453, 14744135559]),
   (1671168, [9808638589]),
   (1687552, [4201841739]),
   (1703936, [1816383938, 2643661087]),
   (1720320, [11740063081]),
   (1753088, [9787610190, 16408147514]),
   (1769472, [13672404315, 16801550499]),
   (1785856, [6356808734]),
   (1802240, [7196614752, 12219437975, 12609323519, 15688995318]),
   (1818624, [13860373942, 15578714940]),
   (1835008, [5661519904, 7873065033]),
   (1851392, [970200167]),
   (1867776, [11762218156]),
   (1884160, [4286935338]),
   (1916928, [3208849250, 5305897042, 13615826396]),
   (1933312, [1888502028, 9905168862, 14102347788]),
   (1949696, [986038649]),
   (1966080, [6178317650]),
   (1982464, [6757262905, 16743929025]),
   (1998848, [15758356489]),
   (2015232, [15208580954]),
   (2031616, [2418218582, 17160185191]),
   (2048000, [3886315413, 14842701544]),
   (2064384, [4322505749]),
   (2080768, [2735935695]),
   (2129920, [7718858796]),
   (2146304, [1775498543]),
   (2162688, [14072026114]),
   (2195456, [4185133163, 15862190864]),
   (2211840, [6257119584]),
   (2228224, [7516211002]),
   (2244608, [14092935338]),
   (2260992, [3029652780, 3117524327, 15827226669]),
   (2277376, [5482152146]),
   (2293760, [459310573, 14547100511]),
   (2310144, [10160842478, 15260222367]),
   (2326528, [795026765, 4745995725, 6831747235, 11359359471, 13919881016]),
   (2375680, [1490150855, 6765670737]),
   (2392064, [5129778985]),
   (2408448, [9210893850, 11256616352]),
   (2424832, [15808350082]),
   (2441216, [2071295739, 3785609365]),
   (2457600, [8367833161]),
   (2473984, [3166896562]),
   (2506752, [8667791477, 15269581830]),
   (2523136, [5553328465, 6592648464, 8854374050]),
   (2555904, [3064342069]),
   (2572288, [5083738874, 6973411494, 11308110401, 14373884818, 14878511796]),
   (2588672, [12147791471, 12845323302, 14029086915, 16312017250]),
   (2621440, [13000585502, 13387277120, 13739807120]),
   (2637824, [2961428737, 15626003309]),
   (2654208, [4184187997, 11953889834]),
   (2670592, [1439834895, 6919677488]),
   (2703360, [2293502824, 3100677748, 14190757716]),
   (2719744, [15375492944, 16184091413]),
   (2736128, [1467287171, 14238937395]),
   (2768896, [13834081711, 14271244230]),
   (2785280, [7551046796, 7940989156, 13430284458]),
   (2801664, [12381852225]),
   (2850816, [6747956259, 7357981052]),
   (2867200, [2110976732]),
   (2883584, [778421645, 1228023008, 14614139471]),
   (2932736, [2131023450]),
   (2949120, [2803226380, 6279242073, 9711068916, 14906630889]),
   (2965504, [9911510386]),
   (2981888, [2647839572, 13590734700])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem range7Sparse5_valid :
    range7Sparse5.all (sparseValid 22000001 12000000 range7Tail) = true := by
  decide +kernel

private def range7Extra5 : List Exception := []

private theorem range7Extra5_valid : range7Extra5.all (validException 22000001) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem range7Covered5 :
    Covered 22000001 12000000 3000000 2001 range7Dense range7Sparse5 range7Extra5 := by
  unfold Covered
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def range7Sparse6 : List SparseBlock :=
  [(0, [852901991, 9317897790]),
   (16384, [9368113806]),
   (32768, [1209450575, 4622492001, 4933955852, 6657610375]),
   (49152, [12985906490]),
   (65536, [587559233, 6781482051]),
   (114688, [7551952214]),
   (147456, [610628381]),
   (180224, [16029716912]),
   (196608, [6160570168, 13168423454, 13558339046]),
   (212992, [1427470159, 3566588636]),
   (229376, [2800927392, 3111228347, 4420997642, 7379059123, 9521259786]),
   (245760, [5779084587, 7565673216, 8043876683, 11346986439]),
   (262144, [3406071137, 4998635592, 13858006385]),
   (294912, [4555382801]),
   (311296, [9077728975, 12836874006, 14257505028]),
   (360448, [3800064177, 8203379344]),
   (376832, [16626622689]),
   (393216, [7638898308, 13885367317]),
   (409600, [2588274729, 6948180053]),
   (425984, [5361628908, 13060069083]),
   (458752, [4340425160]),
   (475136, [9584239753]),
   (524288, [13085185104]),
   (557056, [12286579639]),
   (573440, [12407923103]),
   (589824, [16666407085]),
   (606208, [3539215899]),
   (638976, [2837554934, 4411433275]),
   (655360, [10342445323]),
   (704512, [3469811775, 4327670715, 13091737732]),
   (720896, [15855719212, 16950482711]),
   (753664, [5010355493, 8800957828]),
   (770048, [12634493455]),
   (786432, [5329044501, 9116571310, 15116509217]),
   (802816, [7654638505, 10968531554, 14818830226]),
   (851968, [13604484189]),
   (868352, [8299569739]),
   (884736, [877782660, 7225997051]),
   (901120, [9565173014]),
   (950272, [486814433, 3509724451, 11215642689]),
   (966656, [4405289087, 9690148956])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem range7Sparse6_valid :
    range7Sparse6.all (sparseValid 22000001 15000000 range7Tail) = true := by
  decide +kernel

private def range7Extra6 : List Exception := []

private theorem range7Extra6_valid : range7Extra6.all (validException 22000001) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem range7Covered6 :
    Covered 22000001 15000000 1000000 2001 range7Dense range7Sparse6 range7Extra6 := by
  unfold Covered
  decide +kernel

private theorem range7Represents (n : ℕ) (hlo : 22000001 ≤ n) (hhi : n ≤ 38000000) : Represents n := by
  by_cases h1 : n < 25000001
  · exact block_sound range7Dense_valid range7Tail_valid
      range7Sparse1_valid range7Extra1_valid range7Covered1 n (by omega) (by omega) hhi
  by_cases h2 : n < 28000001
  · exact block_sound range7Dense_valid range7Tail_valid
      range7Sparse2_valid range7Extra2_valid range7Covered2 n (by omega) (by omega) hhi
  by_cases h3 : n < 31000001
  · exact block_sound range7Dense_valid range7Tail_valid
      range7Sparse3_valid range7Extra3_valid range7Covered3 n (by omega) (by omega) hhi
  by_cases h4 : n < 34000001
  · exact block_sound range7Dense_valid range7Tail_valid
      range7Sparse4_valid range7Extra4_valid range7Covered4 n (by omega) (by omega) hhi
  by_cases h5 : n < 37000001
  · exact block_sound range7Dense_valid range7Tail_valid
      range7Sparse5_valid range7Extra5_valid range7Covered5 n (by omega) (by omega) hhi
  exact block_sound range7Dense_valid range7Tail_valid
      range7Sparse6_valid range7Extra6_valid range7Covered6 n (by omega) (by omega) hhi

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def range8Dense1 : List Base :=
  [⟨[(11, 1), (2, 9)], .all,
     some 0xca729164872a09ab28714405145a8a800ce8c22e8a00765a80485a960902054429a9e8c3b2d5a44872020a3cd2a644f05b643192398c9d94d582035b15750b33f790279659cc03d09d0ca9b021607d1e6702216087e742a51abbc467d259e8cd04050c490003d63788e917cbaf019101801ffec9705130282614bcc0eabad0388a769238c53819ae6354704954dd9a8398d0c22ecc206a4aa04c50942402378469a8e966a687a4691a334e2cc22a04e004ac0092aa049c54d1c20b5a1d040773d319659579dc2150f502a91033e67d3a7f62313097ea43a40d01c5219171e80e2481020b0803429788ed16f3ab01e1056109ee4930d760291abf04e7ea3bd0e18c361e5840189d24439433ca4c9d120390d796864c30184a265cb890248a769c6b42c16487a628ab3a714425505a8ec00ca8402ea200f65280c05b0e0d00056040a9ec933a55a458f002ab1c93a641305b6631b099cc8994d502c15911758b1bf790270e49ca43c48d0c99b0a2417d0f6501a94106a742ad1abb0467e229e0c504050e590001dc3741fd37cb6d159203901f5ec9707030222654b8806e9a54388a769130c73819aa2241600514db8a8018c8c22ece006a4aa04c5894010227c469a8e867a2d7a4491a320e2cc22e04f05cac3092380c9d54d1820b5a1d250b33d719279459cc0350f50ea93031e07d1e6f62016087e243a50c39c4219259e88d24810c4b0003569788e917f3af01e1052009eec970d5302932b734e6eabad0608a761238453899a6635470c94c9d120390d696264c30084aa64cf8942482379c694ae96486a720293a334c24d06a8cc00cac400ea200fe56c1c20b5a1d040671d0b96c93395ca558f502ab1833e65d3a7f6231b099ec0394d501c1311175c90e3780030e48c242c78ced90b18201610d6101ad41269740ad1abb04e7e22ba0e104071e5940119c3543b437ca6d9d9203905f568c54703862265cb8806c9a7698⟩,
   ⟨[(89, 1), (2, 6)], .all,
     some 0x8042a082f21c039022614910277023289a11c01134a42013b8103e8d0660028ad65009dc1c5e218772004d2a2a044c1e2913c3190224b5950277011499e04c01125a0801338301cc70664009a9254099c18184686720449492a046e146d31c1b90222859402250737d9e05c8143584a8123851a64300440a9ad2540990385a628670050d6928048e002f13c3b80024a5900267031398811c80535a4a8032871a40506e00a9ad45009d40c5f238632014d2b2a04ee060930c3b90206840402540a0508e1dc81115a0a8110801b44704e40a9a860408d42c1b2701700548402804ee046f0342b100a6b41500370e3649e1dc81534a8a8133878b6400ae40a9a9044099408d26307720505620a04ae124d3142b902a6b41102770a14d9a18c815042ca8113858b4070ce00888d65001c43cd66205300045092804e2142b9341b900a6b51502670b3699a0d4810252ca812b818a6450ee40a9a961409dc1c8224827205416b2a04c40649b3439802a6251402270d15d8e1dc80531288813b879a44f0ae4089a9254099c28d3478472054d492204ae046cb141b802a6858402650f27c8619c805352ca813a859b2cf0ce00a9a464008dc24d7618720014d2b2004ca0e2b9242b900a4a095027608048021d8811342c8813b029b4ce0ee4089a144408dc0495078372054d4a2204ee1e41a100390286949502150636c161cc8153408a003b018becf08c40a821254098c30d2668570044d492004ce1c6f93c32900a0b59502730736d1409c015252ca013b878aac90ea002125050095c10de628632004c6b0204ea1a0db1c3380286a1900047031599a0980001524a01098112c8f0ce002125650095c2c9f268050014d092804ee0c2b93833800a6a5940267072798e15c00535a02013a8312ecd0ae402129054001c081b65877205496b2a044e0e4d32c21902a2a48502720404c8e15c01535a40011a8613cca0aa4009ad24008d8284f438572054d482⟩,
   ⟨[(47, 1), (2, 7)], .all,
     some 0xe5526c4600e308e4c888217615881110436f2b026230035e420680400f942a0d084215705c11118436b2a814210005a5726856106ac0401084017294c1b15842af2b132290869e1606c461073ca64488c20578149911002ef2b1162a081d6460281210c3c8e4d88020c695c9a01003692b932210039c570044610bbcae4d08821e281c88158432b039022a0038a560244600dbc8a4008c21b401c8b15001af038260b0835c1722c4600fbcae4588421f704c9914803ef2b912220861c5006c401058cae4c8a021b790c8b118406b2b1160a086da432244010738a808888203795c9b048016b230162a087d6050644610d0cae4d8a420e79589a118438f2391623004c6532685410dbcac0d88c21c495c0a10841ef2b90221001d65706842005aca80d8a800f205c1b14843ce2a9022908756572645200128ae4580c21d70488b10840e72393623082de562200610730ae0c82c00d78408311843c42b012200039c4724c4610d842a4c88c20f291c1315841e50903202003ca0720c52107bc264108400a781c1a14801860b9162a0028c1522c1610508a6458ac216695c8a11001ed299222b0879c5324c5400b30ae4d8a800b101893100014e0a9142200352572245400cbc28010a801a794c0315801092993623001581724406107b4a6400ac00f595489008418e020342a087de0326844008b824048a400951549b11001ce2981629084ce4526c52107bc2c0d8a000e79549810841692a93409006de5720450006ac8e4d08800d79549b110430e029262b083de552205600b9cae050ac00f79589914040ad2193001087165624c5600ebc8a458ac00e790c8b05843ce0a93223003da5722c42007b4ae48888219215c09158016d29020290838c0720442002380e4c8a400f71589b15843ca028302b086184326454006302e4980421a59089011801ed0193623000da1700c56107b48c4882c00b59541115002ce2b93023003941326c10006bc064580c20e795c1901041e72993623087de50068541033884058ac01a19588801801e72b91409007d⟩,
   ⟨[(31, 1), (11, 1), (2, 4)], .all,
     some 0x4a54228485ac57090b28861236e1142460e2b8091bc560928788610527018204de2380992817080068ae1222215c04e5a2b000d98430911702810367158242d60b849cb401010950a610569144242102a0400b857091b38260274f15c046840b8481b006093350ac1246101c20acc0b049c2c520833482a1212801c24ad4238405a453083330860236e104246562b8485ac56092918a6125270542061e2384918c55090b28a61034e15c2465e2b801d38470910788c00223158206de0b849cac030101502a1232914c20a402a040db057011b70241236f140046060a8480b407003a50a41256915c240d80b048018170833582a1266015c24ac02b808530530933500a0014e01c24ad609849c2c50002b00aa0212e044242562384858c57090b28861236e1142460e2b8091bc570928788e10727058006de23049d2817010068ae1232a15c04a502b000d88530913702c1236f1102469608848cb407012950a410569140242102b04003817091b18260274b15c244802b84853056093350a80246b01c24ade0b849c2c520823482a1212805c04ad4228485a457011b20860236e104246562b8481ac56092978a612527010206de2384998c55090b68ae1226215c04e5e2b801d3847091178a800323158202d60b841cac03010950aa1032914420a102a0404b857091b38241234f154046860b8481b006013a50ac1256105c240c80b048c28170833582a1246815c24ad02b848530510933700e0214e01424ad629849dac56090918a61252e054206162384818c57090b28a61236e1542061e2b8019bc470930788e10223058206de23049d2c130101482a1232a15c04a402a000da057011b70241236f140046160a8484b407003950a410549150242d80b04803817091b582e1264115c24ec02b84853052093350aa0256b01c24ade0b849c2c50002340aa0212804c2⟩,
   ⟨[(7, 3), (2, 4)], .all,
     some 0x2162c58b102e50a142c58b0304400162c18b0428588160c503122c588162e18b062c588140450b142c18b962c58114204cb142c489162e583162c48a0028488060c18b1604589160c5cb0024081162c183140c4801708483120850a960c58b020c4ca162c483060c10a1628483062c48b160858a962c18116284811608589162e50a162c50b130c18b0624582940458a162c401122850b142c48a162c100172c083140c10b042c509142c1c9162c589060648b022018b132c189162408b160050b1428488122c583122e583142c189162848b140c509960c48a162c542042c1821402180100c583122c50b160c482062458b062c448122c58a020010b162c58b032458a062c5839620082162c14b120050a1604583062c40a142810a002c48b9624489122c581042c581162658b062c18b152c102162c483842c40b062c18b162c48b162450b062c08a072c58b022c08a162458b120c1cb162450b162e582122850b172858b162858a162c48a1620589042c402122e50b140c403162c5890628482942c50b062c5cb162040b062e08b122c408060c58b142c50b122840314245cb160848b1028589062c48b172c589142c489862850b16284c2160418b022c489100458b142c08b1224580820c58a122440b162448a142e489162808a052c40b160c589962c188160418a04045880608481160458b172c58a122458b0628582022454b042c482062e48b160c482152058b062c501122c181062c50b160418b0426488160058b060c582122058b842458b122c5ca060c58b162e50b062458b16245831424588102c18a042c5c3160810a162c48a160450b152850b062450b960c58b14285c9042c18b162c18b14285881604580160850b902c10b060c18a062c50b060a483042450107245891424409922c083040c58b06285021428589122c589070450b062c583162848b162c4c⟩,
   ⟨[(67, 1), (11, 1), (2, 3)], .all,
     some 0x82581c6424a10403500b9288225600806289a2e0048a08140d50255a221319c2013001e9c0512b30103740cd30ca08450206e093a51901882100c113a12129a494081aa272a82124b38002244f9788a4d060802881ea81901a8e1001802e1802935002818a23cb04132930501104b9184864230004a88f8b194cacc1001d1134e300001820190204146526108403404a910822d62080428982e0909248040d513f52229b5982012825a8c0102a101035409528ca0c650a06e003251949a821405513b4a129a09c081ba07e9c25163200033446978ca49040a02e894a5190128e100991361a021359000082268b02022838501340f060404d060000889f89104cacc1009d12b0c30901182819a23cb4653292840310429184a29230804289d2f1949a481001d13e56229b59820028258186406a10103500bc288a2d600a06e8832f0148a08140d50254a321b19c201b201e942516b30003740cd78c200450a02e097a51901882100c913e120292494081aa272b82024b38401244f978884d060002889e080808ace1009802d0810931082819a23ca06132938500104a9184a64230804a80f8b194d8c81000d1125e320a49820190250146426908403404b928822d600806289a2e0848208140d513d5222935982013824e8c0502b101037408d20ca08650a06e083251949a82040c113a5a128a094081ba07ebc251633800234479788a49060a02881ea11901a8e100190361a02135102818a22c302122938501300b100404c220000888f89194c2cc1009d10b0c30801182019021cb46536108403504a910ca2923080428982e1949a48000d113e56229b59820128258982506a1010350015288a0c610a06e003271948a821405502f4a129b19c080ba01e1c2516b20003744cc78c241050a02e896a5190128e100d91361a0292490001a227ab82020938401244f968084d060002889b88100cacc1009802b0030911082819a23cb4613292850110429184a28230804281f8b194d8481001d11a5e329b588200b⟩,
   ⟨[(71, 1), (11, 1), (2, 3)], .all,
     some 0xe258280001a201074dc610708502440ca4828c28090a240819c9371ac0529c4810090a6c2522851880007c34544a4540512000746080160880e00800c85050840929c41102780203581a53008005f00484101487114009ca938d00e84c008802dc05189102880d102f9a0e1081a13892201b549c4b064a711440224990548e94226800ec9151ad1c09c44001cb044158204001a201254c821470a310440cec1a8d60c94c068815cd37184112180c00118a4e2122041882206c34dc6b4148412000746888548890e24881d0d271280d29401100f82203583a13888003d1454080548511440988090960e840008804d0011841d20c4510279a2a3481253090204f449c03000a611440242930d48694e20880e5d151ad1c0844d101c98441500a4089a001b14146942023104006ec198d60c94c068807453218519014040010b04e2582801082201470dc6105084024409a6828c28810a240819cd371ac0529c4910090a6405a2853880007c34540a45005130407c6080960284c00800494050840d29c411027822a3581a53008005704dc4101483114009ca938d00e94c008802dc051ad100880d101d9a4e1501a03892201b509c4b064a71044026c990508e14e26800ecd141a91c09c440014b046158284001a201254cc21470a702440ca48a8c68c900228815c9371a4052184810090a6e2522051880007c34d86a4548112000746880168890e24881d8d0502c0909c01100f80203583a13008003d10484001485114409ca9b8960e840008806d4051881c20c0d10279a0a1081213890204f449c0b044a7114402429b0548e94622800ed9151ad1c08c4d101cb8441580a4081a001b54586147023100004ec1b8d60c94c0688154d36185110140c0011b84e21a2801082200c30dc6b4548402040ba68a8408890a24881d0d371280529449100d0a6005a3853888007d34540a05485110407c8080960284c00800490000841d28c4110278a2a3481a53008205f44dc43014a611040142938c48e94e20880a5d051ad180844d101c98441501a0289a201b10946b464231044026c990500e14e26880fc5121811909c440014b04⟩,
   ⟨[(17, 1), (11, 1), (2, 5)], .all,
     some 0x450962a418d24ca9003001320b19254c10c74132a039101c692854170a4a0d018e90664170a0319058e82c449732089825cc92e7415324a15248402c64923a0991250a02a4401180b1505c6922701438039d050a824409612031d0488800201338091421c680c70162a039d258882470162a4a94008280e1483104a9c218a82e1496224b18014c920748428498424ca82a34042a4b9104400243407380391054690a5005024b0d058e926649728030d058e90c641732020921c490c74172a0b81058602c4497180b9d240e82e4001320a1105ce8265094180b99050a02a509632491d25888202401380915050280c04121a039c01ce12a7012284814008a80e041202031d248882434933a421c00ce9047486204885244882e34162a4b8504420281405184b9005c690a5414000b09044a12470962a010d044e9087001320b1921cc10c74172a0191058692c54970a4a0c218e82e64173a0318058e8244497120898254c92e7000324a15258002c64023a019105020264403180b9d01ce12a7014384b15058a82c049612031d048880420133a081421c690c70962a0b9d258882e74162a4285008202e148510489421ce82e5496224b18054c02074862a418424ca80a34053a0919054812c34122a0391054692a5007024a0d018e9066417280309058692c4497320a1821cc92e74172a0b15248402c44971a0b95250e82e40013a0a1105c6922501418039d050a026509632490d01888002011380914218680c64163a039c018c02c7016284a14008280e1493120b9c258a82e348232421c01cc924748420488524c882e34162a4b81044002c1407180b9004c610a500400030d044e92474972a010d058e9086417320a1921cc10c74172a0181058682c54970a4a8c218e82e6415320a10058e8244496120b99250c82a7004324b15258082864003a09950502026040218039d014e10a3012384915048a82e049202031d048802424933a001c20ce90c70962a498d248882e34162a4b85044202a148510499025ce82a5414204b09054802⟩,
   ⟨[(11, 1), (3, 3), (2, 4)], .all,
     some 0x6934824d268241805040349a49269108245269240a4d249309a4106930024c268049a4c249141a49268349245061049a4c041349a40229340245061249a4420834080126834004c269041a0d24934184926904904d061249a4c209349a4922130924c221249a0c20934980826934924d26024980d248348a49269308245269200a45208109a4126830024d268049a4d049141a49068349245069048a4c049349a4026130024d060049a4c24010080826834124d269049a4504034984022914824d061241a4420934980122114924c269049a0c20934980926934924d26120980c209349a4826130924c260248a4d20834884926930004d268241a0d048349a41268309245269248a4d049349a4106930024d268049a4c24910084926834920d261049a44040348a4022934824d061241a4420834080126834904c26904980d24934180906914924d261209a4c209349a4922130924c221249a0c20934880826934924d26824980d240349849269308245269240a45249109a4126930024d268049a4d049141a49268349245069048a4c041349a4022930024d040249a4420014080926834004d269041a4d04034984122914904d061249a4c209349a0102130924c261249a0820934980926934924d26124980d249348a4926130824d261208845208109a4926830024d208041a4d049349a49068349245069248a4c049349a4026930024d268049a4c24910080826834124d268049a4504034884022934824d061241a4420834180126934904c26904980d24934180926134924d24120984c209349a4826130924c260248a4d2083488492⟩,
   ⟨[(73, 1), (11, 1), (2, 3)], .all,
     some 0x760081304c23003c18ab004098a010908e0c1884200d510b5846470cc20006a8c4642721974400505420b201d1813284218a41700d6881d040001828ad06d00080810a4c0448c25810145085334e0f61b904192002920717b088065d14014c5209484d4626c80022c9c1e013038025004114c0c410d089808001ba70530988a4c9001458189d00145084800a4a105cc14a3172000134442f40bc14290040938000b016844c8020091109d84e050e82000289c4a422a1974408115422160191893280018a015001c8c1c040045538a5867420cca1086e044c821a00745005234a0f61bd00192002908717b0de865994004cd28ac829402e8810a609c1ec15818025084354c05213d0c9808000ba71790488e4990014011819805072088008449858416821500005140c2d41a00421000093850130148c4490214dd109d84f450e4800a4a184e822a19760081304c23601c18ab0800082010809e0c10842045518a18024304ca100628c44c25200744005030a0f21951813284298841700d6801d84004d928ad06d40080810a4c0c58c05810145085374c056139049808028a2717b0c8864590010c528948450622c80006c9c1e017038025005114c2c41850cb0000013a7013098084c100145c189d00b410e4800a4a185c814a19720001344c23003c14ab00409a8000909e800c84200d1109d046470a820002a8c4a427a1974400105422860191813284218a41500de881d000041428ad06d020c481084e044cc25810545085334e0f61bd04192002908717b09e865d94014cd208c849422ec0102289c1e813838025004154c0c010d0c9808001ba70790d88a0990014001819001070008008469858c14a31520001340c2f41b0042100409385003016844c90214dd109d84e050e420024a184ec22819760080344e23601d18ab2800082015809e8c1c840045538a18424204ca1086a8c44825200744005030a0f019d1011204290861730d6841984004dd282886d402e8810a640c1ac05818165084374c05213d0c9808008b2717b0c8864d900104128118450622c80086c9c50416038424005050c2d41a00430000013070130948c4410014dd189d80f450e4800a4a180e826219⟩,
   ⟨[(23, 1), (2, 8)], .all,
     some 0x191410b1000942507ac0a1f51803ca328050250f8cc20e48800a92085004407a08a0f41041c11003d06506840a0d4000089300354600ba4c20649142aa0281422407844a1741041e03086504506a84a1a59841e80082106107048a1840941c82083c06102084a0f40943ab0281d2610e88c20b19941681083d4440ca4c20f08100e01083d4600f88420d59141e9308650610580c01718043601282566106808a0650140610003440501ac880f01941a9108754210200ca0541840a93087d0240500080b41942e81207866503a0021f49841a80002d0010820001659841aa0087402508a8421808141a0228384250684880f49103e102861245082cca0f51901a81207104006a8881d40140aa0081d04505a4880551903a8228254650a84c01c50841a91283d2040424480e50143e90287c0450f204201499414b308010450cac800d49042613283d26003a8ca1941140a0328302010f2cc21909842c90283566407acca0c51003632201804006a008164084368220302410ea0c20509941a92082d44106a00a1501103c03283d66502a44a1d18942aa220554010720ca0f59943c82287d20506280a0910841e93087d4440aa8820c58943893282c2210ba48a0940143a33204d6050aa8420b01042ab328716050f24821559100683087104503a08a0141042032283122007888a0c51803a92283424402248a1f00803aa12828645002c0a0c41941282002c00507acc21d499012a3285d2650c80c21559143e02283d2450fac020f59141e20281524000a4c2014804123300350040624ca0d10941eb320446650688c80d40902e83283926105a48a0351940eb1281524107a0481d118018a3003d46105a0480d09040eb2281d6640f04420709801c9328346200ca8c21f48000621285c24507a8ca0e01140c2208544610d28801d41941aa3081542102ac8a1b51041082206d62503a0c806419410a000550250ea0820348841cb2285946502a0080350141a230819001062002074894008320752650380c209⟩,
   ⟨[(19, 2), (2, 4)], .all,
     some 0x83c4040a000d10482a08284327a8441504960010940002024e50010a1915432308640108008193440248004f5049e21b3d43272840a40c0e010344123a024b1009ea193100078820740c1ea101940232000940498a190c00022804400d8e2182c4326a060b00490a182c00052824c40c882113542022064640016a01290324880474081ea09104325806cf40c86201050323a804740c0e2113842252064c00890a002d03260860840804a182d4220a064740c1aa093c03432840010c92a10344226a060b0088ea09190302a864b5088a2183142072040b40c9ca083d03270844e5048ea13244103806494081c20925032228644100142012c40262004600482a090903258040d5040aa08390124a024f40596a192c02058060f10c0aa101000202020f00494a110d00032004250c9c218250105a020540486a18050107002ca50c86a113c00048024d4001a011390127a02491080e2191803222064b004988191c0123000405041aa10350266a86434088c8081c43270020e1080ca082402278840a00c9e809214305a000f50c9e210190322a860d4089000a0d4301806455089ea103802040840740c000090543272844c10c08019340324a864f00c168092842278864a40d16011050021a844f40c96800114223884030041681838012508644004980091d4206286084048e0003c0026a828b400980013d430708644408988081541028820a5049e818094302a844710c8e011204007a824710014a110441652824e5080e019314027a804d50480a192d41240804410c1c8101c43208864f10092219094103a82045080a012344224a840750496a192941068804b504828083143250860e5088ca083d42072824210c9e000144203a840910d1ea091442222844050c0c0193d4326a864050c1aa093942278864d10c0a8112842228864b1088c2002d43252848650812018104322a064f10c94a090d4301004065048c8103540258060650896a01214305a864f1008e00⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem range8Dense1_valid : range8Dense1.all (validBase 38000001 63000000 2629) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def range8Dense2 : List Base :=
  [⟨[(11, 1), (5, 3), (2, 2)], .all,
     some 0x8c6b1086108c610ac6218c631882a08c22588631042000d6108c420842048c431ac6318c020884b18c4108c031a460005601806218c225046108c4210d4318c2808c2108c220242118c6208c6b0886358c41180631892308c0310801580630ac230886310c6b08423108620a44218d2308c63188624802218863185630804b10423184610a86218c621080a18c2258003004000056308c4208442584631ac6310c020886b1086100c210ac4300142188620882358463084431890300c2a18c61088221282318c6208c6b1886358c40180631816318c231084358463020220886308c6b08422108601a42218d2118c4318c624880018063185221086b18c23184411280310c601880a1844348c21084020850308c6200c62504631ac421042218c6b1886218c600ac430814218861080035846318823081221042a184630080212c2310c2308c6918063588601086308141184231004358c630a022088230884908422108421ac2218d2118c6218c624882300062005421882b18c20184431ac0108c001880a10c6348c2308422189230886208c6258c2012c4118c231842a18863188620a8630896010c010800358c01108210096310c6b18c63008221ac431042300c2918800588601886308d611882110c6240c030a863084220800808c63188231ac2218d631006018c6248c6308c42105611842b0842218c431ac2108842180291086348c2318c621892000862184615882212c6308c611040a1884118862028611092100c210000150c23188031096118c6b10843008621ac40188631842b10c20508621882008d6018c6308c6248c430a86118c220884b08c6308c231ac6018d621806218c605044308c4210d6318c280882208c231a421088421006b088634846310863189220844018c01588621ac63088611046b00c03100620286110d0308c210086240c2218803189431⟩,
   ⟨[(101, 1), (2, 6)], .bits 0x95a96bd2958d4a0a81ad6bd2f58d235e95a92b12b58d6b5c93ac0b82f4ad6342978d6942e1b16b4a97856bca54bd635e972ceb9aa42d631a9781e952f4996d5ec7ade99ae4bd6b5e478da3faf4ad6f4e44a5eb7af4bd4f5dd325eb78f4bd4f0fd5a5e3fafcbd295b4721e2fa7e392307d7e5ebbafcac2f53d5f56bfabeb32f5fc371a9f8debf2f4ad1f5e958deb7af5fd7b5e9faf69f8dcbc3b5f9dafebfa7c7d3a5d1baf6afad8f5571fdfe7e9bafcfb2f5d9a25c3f8f4b56e1d0be47bf834f17f57cac7f1f8fcff57dfd3e7dbf2f0eb3adedac779cef2eb12dcde77db3efed73e5e7be73172f2b739dfa3f7e9feffffb8dfe5f1e9fcf5afaed7fff5f8b6fffbafcb5fbef0fafbffb7c7f7eaedfcffa5ff47dfbdf8de35deb98757ffbffe7ff77ede5f7ef7bc76fe7e7eef74fffa9bf79afbfb3dfbfefdfba7ffebfbfffbf7fffab2f25f3deefef7,
     none⟩,
   ⟨[(97, 1), (2, 6)], .all,
     some 0x10180a000802210100a2b0034408c10280275098205090094602a291001284605120a008520231402300da00080400004000809050b5a403000a0801040088520852222d00210c0186002800002c6d8041140e800630060200168888428a476006100b8a410b5c759041a2a012040c810280230080221148102606604040c3b82400488c04130301402029c69608a044040101880011b0d11a001010000440dc42080246200005108006604000004909d400028080053010060004a2092088432025981382001b48e091042130334801040085891040028158116000620102c5e9044148480471035000016902a600b440067981080040004c5b1440010230c040000808d329020805809060442114050084401686c0c10007140230374a6001066060880283410054a0b0000220204c044500098e509800d01808000622500612080011000808a0023140016000a0202410026980183010152d01005002032880005020ca920c8a0814818c200420000071c2c5020680cd101610022434026000050044980188051307d52045230000800500200cae228882914008840640804213d84800486c08b00361608021041420247600300138a40114f20014123a013c005c40209ae5088a0c11011820622c14403b1280108000483031048a0688a1000101404118190800024a413104209011880084a00da1325082c15011e60040810207854c4108a004f2013028814bf800201462066080a0a04020c65004422b023c80c81800da618108290d001a206e09042d0e0681148c4008202510881288e2600a44402088080141015c0430410080308c0cc5800181ea18a0008010a20480c044c0100c1120a40483000048a24bec22008036060980b02010b183100058320208c094180000388080251c008e402e280029534484000800cf10301080041c83220a40006680180a041947050005810023480904020404a848200180090000828000d051480060e4080100600022020c36089434025901308401a42253140a2b0310409c0208103b8980201d0190406c2c1464301040140a40c300330600161dc0428b004043⟩,
   ⟨[(59, 1), (13, 1), (2, 3)], .all,
     some 0x2010041064c3201080d8860c1620aa015800c1521890d802401020310018404042038050064821002009484ac11010001d04881520b201806281221010c4006c33213208980603120080d1020001219805d82a42101a101082442441030d104640240820d982082501910c182c411002b00182e43121b004c020403601308880840700a00cd0480040139091822822003a09902a41400300c9020420218800d82a426011b00c0624014182040002c31009a054842034612104884882021aa08c80081001930c904a0362183058828801200305c862436009804080a8006111010808014019a094008021212b045000007013205482c006019a048800431000b0d4848023201804580283440800058660172029084068c242091091040c3540190090208366190094068430602105500ac0060b90840680130081015804c20202101c028033010801004e421208a08800a82240a9059008031409108082200321890900424030189001068810000b08802e81121080d184841221220018688232012041068c1241280d0860c126088015800c1721890d0022010200b0098044042038050022025002009884a410411001d044811203001802681021010c40024352130085802031600a091020001619805982a42101a309082042041030d504240000820d986482101a10c1820c15402900182a43121a0040020405201308080840700a00c904a0040039095822822003809902a41240300c5024400218000d86e424411900c062c0100a2000002c3300b9050842030212104084882061aa08480481041b3049042030218305982a8056003054822430008804080e402611101080e014019009000802721290450440054112014828804019a04884043100190dc80c8216018085802830008000582001360a90840684242091091040c350109001020830219209006c430609305100ac0060a90c486c011008101d800c2220210180280114128010048425608a08800e826408905100c033409100086200361b9099046c03018b005068810000b0c4026c1521080d1848410210208186a821⟩,
   ⟨[(103, 1), (3, 1), (2, 4)], .all,
     some 0x49b29008264220140308348368b6512134d24004900834c841b0426802092d20816004414186c24d148041321000a01841261345b28809a6922024c061a64a25021340124169040b00a2020c361268a4020992880500c209209a2d94484d36910126030d325168129a00820b6822580512106130936520104c14402806106986d16ca24269b48809301849928b6004d004921b4102c008028309849321008260a20140308244368b6512134da4404980434c145200a6802492da0896014084106c249948041325100a01841a61b45b2810926d22024c02126022d82534012496d044b00224a0826126ca4020992000500420d30da2d94004d36910126030932116c029200124b68225801105061b0936520104894002806104906d16c220269b48009301061928360949000105b4112c02890820d849b2900826422014030834c368b65021341240049008204845b0426802492d20816004414186c24d948041321100201041261345328909a69220248061a24a2d021340124165040b00a2020c36126ca4020992880500c209309a2914484d36900126020d325168129a0092036822500512106130936520104c04402806106986d168a04269a48809201869128b6014d00492524112c028008309049329008260a2014030834c26836512134da4404980c34c145a00a6802482da0896014484106824d948041325100a01841a61b45b28109a6d20024c06126422d82534012496d044b00224a0c36126c24020902800500c20d30da2d94004936910126030932116c009a00124b68205801125061b0936520104c94402806106906d16ca2426934800130106982836094d004125b4112c02892030d8⟩,
   ⟨[(37, 1), (11, 1), (2, 4)], .bits 0x1c4c225154a5161040452af83e28105824d178104e29042d22d110a954304e0568f97c2d30400e51705410090c0500b024ac0618184162387081341c048460fc5268344824d03c3054b15c6082e0ecac568c26957a500849848da670e8a40c28dc0904f93a307698c294d83d46689c94ae91b8b85020d44d82616cbd56b0cc51caf83ea5b000a2d040844e699065a6e148b45099946deaf99e9db2cc4a9172ac7a65b0788410bcd08098ce69ce7dceb443dca3c4bb7d656189dd9fa1b0f8c2705904e74d8e8d73e80785ab9c7fcd14d9baf4ecf059b9cd65e445bfbd7721e9f9191c6fe854dcc8edfdfcf319ddf45308f0fddf3dcd7dfdf5e16c6dc143ad37e57b38b5d9cfe1b40d0710917dc738b609e4fcedc538f02e8e883d147738739f41d173afe48fb3a3cbda672e6cffa2ffffdf537fe9aff6a372f24eb1cf78ee69f276e9fe6277bde46fe8,
     none⟩,
   ⟨[(107, 1), (3, 1), (2, 4)], .bits 0x4090432042480090412002580090412842484190432802484090412002480090412002480190432802484090432402482090412422486090432c22486090412422c86090412422486190432422482090432402c82092032c02c82196032402482196012c02c82192016c02c82092016402c82192016402c82092032402c92192032412492092012432c920b2132412c920b21324124921b2112432cb2192032432cb20b6116492cb01b61164924b80bb11a492dd80b211a692cd10d311f492c911f213f6925d80b3036492db10bb41f4d24f12bb5bf4dadbd3bb496e9a5b53f3593c9acb5bb35b249ac91bdb4936dacbdabb4935c3d962bb497583d968924966825969bb4b3d8acf289a4b3fc2fbea9b4b2fa2e9e09e4b2de2ed20fa4927fbedf4b259aef249f4fb5b379ae92db27fb7f2c977936dad9f6976967facd2ede4fbddf5fee97dfbfb3fd,
     none⟩,
   ⟨[(29, 1), (13, 1), (2, 4)], .all,
     some 0x200a00d022421608009c84000421a2058020022219a090008c04008a08004a405002a0948004144008044020400019000c00e811208104084c40001810d002801600120cd04880460000c404002721a00048024000082004022011209204880680340880c002042521120d00608150020080846024402101006002000090d000a402200005180003000090588644010038044862c102119088068c200038048044c030102009808031010009486a0052129000808401000004482c432201a015022c30601109404481441a2044028020608a091004c04018808004a434002308480041420080c8022414208100500a811610a04804a42001200c102400601030c404800060200c4040025218801004240020a300400600120010c08068054089081824425210009186880100b00898608244033010042820012105000a40120010400020300081019060401400a045060410012000904043040a8050044c334120000800031410009c82a0042118000020401019004482c822200001d0224016090090844830610004c02c022410a0900044000180080046435002009c80001020000c8022406418100500e011618b04884242241a30d10260140110005000800202004104002420a800084e400202000006401020b00c0802807008a084024402201004004881300a0081822800400300006282001390d4008c2520000418020130089001860402403a044860c0221210810284344010058040c21412200080803041000848200056119000820c000188044820c10200a0140224314091080840834208204000c0206080001008404010a00004e435002901c80040060080c40224126111005006001210a04004842240a20d102a01601030480480062020080040027212801580e400208100406001120a30c8802000008b04582042121020d086800600b0009026820400101006202001280c4008c27200105100203300890480444010028044802412000808102843400880500444104022011808021010009486a0056029000028c010188044800420⟩,
   ⟨[(103, 1), (2, 6)], .bits 0x296d018456d84f004c483512c2821d426408b40cd04a032a240124388412030231858086509ac66a64aca490163897207caca41000905b433825c08e16b05c0a5d89e41e90e013e874ad64b2d23315e87184b09516e91ee24c0d349fd69b452156ada03e86f958694c89b02d86bd19045ba4b08382fa570d65acc6ad52e90aed6ba4d6a882f60a5858ac28b00a7b4954162c86a6da424db13001fc1090ee4b295b2022b0329650544394e0183af743f550e47404d0a3ccdd2df1c883306562c87f74fa2472cea27573e5ce14326d2bef1fe1ab0b926342b636c4514db46645941991f191a6af06362ce47e9d6ce2ceeb02e0369f1ccb7ab10179aee276adab179d50b951ba6643e9cde07a7ff72f0b6adcd12e9e6f0b6998857850a8f344e2512b4fc9081ac75ae8588171d1,
     none⟩,
   ⟨[(53, 1), (2, 7)], .bits 0x48000508800c0055628750808140030100800320b00408002a13042281080a55000000602416090020010300540ea0402200056a455225000002440840060285080044000400288162080a020108a14058214d0030500441080814a124200c0128880c0014340a40684815094002a0540200048024000f55404c200a84082815400c09a0100412414250188341d200110b4949821586004a0a001c820058210120300c09141e220d4219148770101125217024888059180084000404105811a12210042982444609010a0c0ae80ae060e0918123920243860a1644a15092251388c10912a5c279c8250008a406020d0c0101021642a0180a071a200a1340184a1a4043a50060221540169d1c5300b20c9a2109500182a60484898c82cb9211ca932838a00a70d90208d827822e000a4fc250f02600010587244b150a02bb386c0104490488be5c9,
     none⟩,
   ⟨[(61, 1), (13, 1), (2, 3)], .bits 0x4260022002205020412261220112200230110210220120212221002002101020002201202028201a281a30132211220102212a0810201a20112201220102211a0818221a22112281a101a22012281a020a20112281aa21ba211a2810a21aa281a381a921382902081aa00ba291a301aa21ba291a1a1aa210a291a381ba21b8291a101a8202a391a9a0a821ba311aba0a8093a3b18b81a020b0391bb819a293a1a1a1a83a293a281baa12e0532361aba8c86a6831418859e2c3336183a842e2f233fb2b19ea83f3319bd00a22f2307b8948cb43da11dbd85acad88358824882cadb11dbc949c01291938dd5c9c9de5619c44fd2d0c7d08fddcb43de975fdd5f5fd2cf1697c9cecdc6d4c3955ede773ef7bf88e9fbfd7cdebdffff3f3e19afcde77ffe5bdff5ff6ae9fdcfe75e63ff87f6dbe6eb97bcfd2ecfed87edfbfbeae66eaefb6d2dfecd7e7e,
     none⟩,
   ⟨[(29, 1), (5, 2), (2, 3)], .all,
     some 0x44a10c020800208061004401086a000611802212860105001040b0802240c631002310c010084b00020408201a421100630080118c6048040120410014100c290880310040024230044210802080020800102440100220006318022508600040010403080220004150022184011014300828008205842112062100010846000842580010204100d0108803188400846302402105020000a080414044000822001630802210860104001040308122000631002308401128430082000820104211002212800184000080a180414004102c20089031880008c610044212c0200102080690844018c6200461181221086810000504030a422008631002b08c0110843000200002010429100621080018c2000142180410004100020088031814008c230004250c0202002001610844818462004631802210160100081040348420004621002318c0910043400200282010521100631800158c60008421804100001008214880218c40084430000a1040208002080610844008c2a004631802202860105001040b084224044210023184011084b008204082012421100231880118460488001a04100141008290880110c400ac610004210c0208002080610a44018c6200423180225086010400104030042200c425002308c011094300828000205042112023188011042008042580400204100121008031044008c230244210d020800a080614844018c62005631802210060104001040200522004631000318c0002043000200082018401100630a80110c600884a180414000102c210010310c40000630040212c020810208029004401882200463101221086810400504020a422004631002b184011004100820008001802910063188010046008942100010004100c210880110d40008630044250c020a00200161000480084200423080221096010408104024842000c6310023084091084340820028201852110023108015842008042100410004100421488031044000c230⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem range8Dense2_valid : range8Dense2.all (validBase 38000001 63000000 2629) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def range8Dense3 : List Base :=
  [⟨[(97, 1), (7, 1), (2, 3)], .all,
     some 0x90020041130e54b140a080120c0c8122858b920800914001c20620500042e44810284c007200400020489022208016064881202440942e5810422103140058182040cb850a0c19008440062c042962c4c1160e408130050282260ca96281430026180802440b16240001228003840444a000a4ca1020508010e4008200409170444100240cb1024148822a4ca0202442062800a0204181870214182200088004482852e489822c1c8112604a05044c1942c40206004c3022048a162c48200245400608188140014a952044a13021c80404008122608802005819620482900654b9604148840c5000704083022e14283064021100108040a5cb120458390224c01402089862a588050c0098604409142c589040048a000c0021128002862a4081426042900208011245c1110400b022440904200ca962c082910808a002e0c106044c284060c80422003160814a162408b07204498128141130454a140a180130c088022858a120000915000c20622500052654801284c08620141002248b832208016045881308441152c58105220021400540020c08a84080c11000440062414297244c0160e408920240282261ca16201430026181102450b1724100122a003040c44a000a54a9022409800e40282004491606441002c0cb1026008032a58b020a442062800b8304081160a0018320108800c582042e589022c1c8102404804044c3152c50286004c2032048a162e48200245400700008940014b142044a12021c80504008922e0c8820048116204c2110654b1604048840c5001606081032e0420206402110008b050a54b13045839022480940a089872a58a040c0098606409142c4c9040048a800e1031028002972a4089424043100a08010244c1900400a032c40985220ca972c082900018a002c04106065c085060c80422000160a04b962600b062044⟩,
   ⟨[(53, 1), (3, 1), (2, 5)], .all,
     some 0x21204005a41049848a0524020984d04124410424024080414822d309144b48041b0990804090006804c100969005a2582884900834014104912410880d82012d220348a4512920106824c209020801221304021a44149908a21a4020d84d840240104344360800348229205140248001a0890824882006c048100869141860a2884100036130104902010d909820109208248b4502d20104826c209024001b21200025245049848a25a4020d848841244000360360004208a0c221144b08041a0900824892086804c000869145a61a2894100836126104800400d80982010d20834c84102820102c228209224001a01a04021241169068225a4020104d041244904364260004348809329044a4804030920824812084c04c100049045a2522816100826132104910410d90d00010d20824004510920106824c209220821a01b04021a4416812822504000d04d841200900360360800b48a0d22d140a48041209b0824800086c048100049141a40208069008341361049004009009000009228b4434502d20104c24c209224821301a00025841069068a0104020d009841244804220260804a48a0d109144308041b01b0824812086086c00012904524520806900814024100912000c009000109228b4820112820104822c201200021201300001a45169100a0504020d041840244804344240804b48a2910d040248041b00b0824882004486c10086904120120814900824132104912410d10d020129228a0824512d201068260201204821901300001a45060948a0524020984004120090034034080034822c209140b08041209a0824092004886810086914524122894900830116104802400d00982002d228b4ca4100920106c0642092048019⟩,
   ⟨[(73, 1), (5, 1), (2, 4)], .all,
     some 0x4400016042d411804b108421a8615a04a0a5494014912821005420ac210846840c435a102400011246252029181020000b0016a0880a1884010d4308d021052a4800a4a9414806a1856100423080621ad080a000089231290908c41100005800b5846052c4a1082a1846812829505085250a0a40350c2b084291a00310d6840d0000449188084846248800024005ac23009420084310c2b40941088200082210520588615842108c281886b420680002248c4a40423124400016002d611814a128021a8611804008449421495082902d4308c010a46140c435a001400011246250029189220000b0206b08c0a5894210d430ac025042a0a00a4a8414816a18460085234a0421ac0818000088231080108c49100005810b58460528421086a1856812829125005054a0a40b50c2b084211850310d6840c0000449189484a4620880000c0858c23009625084340c23401410a92842822105201a8611802148d281886b40068000224844a02521104400002000c611814b128421a8615a04a0a549001414282902d430ac210a44140c4358101000011046252121188220000b0206308c0a5014210d430ad02505224810a4a8414814a18561085224806218d081a000089031090948c4910000581031846010c4a0086a185681282152400425420840b50c23084211a5011046840d0000440189400a4620880002c085ac23028625084150c23409414a90840928504205a86158401489281886b400200000248c4a42523124400016042d611814312842188615800a0a549020491080902c410ac200a46940c4318103400001206012121188220000b0216b08c0a1894010c430ad02505224a10a089400816818561085210a0621ad081a000089231210948c41100005810b1844052c4a10862085681082152508524420a40b50c03080291850310d6800d0000049189404a4624880000c081ac22029625084310c2b408414a9200292a505205a8405842108c0818823020480002000c4a425231⟩,
   ⟨[(101, 1), (7, 1), (2, 3)], .all,
     some 0xa800a0ca900c442162c1820204500002e4c08328181900204102020439320509800a582902a14011205cb130c44297024c11428089060c088870048a1220081100400b0408509130e0c30500083002c142120c0cb902800a95001011520188042c583040448a00005c9010e50306200408204001822444a120014b0520542800240b9626188842c0490208541900c581110e40980044010220480960818a1226541020a00106085c2042018117005000422002832a40311085898608089040840b13021ca020c4008104080830c4889024002960a4088500448162c4c31008580930450a822c1cb02221c892084880204409012c10394244cb830c100820c10b85084c3030e40a00085000406548062210b130c10112081081726043900c1c8010208100061c991284c005281481408008902c589862014b800408a15045839604443912450910040881202582072848996061828104182170a10904065c8140054a80080ca1004442160e1820220502102e4c08728183900204102000c393225098008582900810011205cb030c4429600481142a0cb072800887224ca1220081002404b040e509122c0c30402083042e140130c0cb902800a94001410520188842c5c3000448804205c9800c50307200408204041072640a130010b0420542802240b9404188852c0498228501960e581110e4499424401020048012081ca12245c1060804106085828024181962050015280028308403010858b8608089140840b930010a040e4000004080830e4c89426002960840a8500448072c481010a5c0930450a832c1cb022014883284880204409010c103942440b830c140820c1098508481032c40a002a54005065080602109170c10112281081726003940c1c8010008101061899028480050c1081502008100e589820210b012608a14065839204403110250910040880200582072848987061828104102160a1098206548140050⟩,
   ⟨[(109, 1), (3, 1), (2, 4)], .bits 0x10082410082414082410082410082410082414082410082410082414082410082410082410482410082c10482410482c10482c1048241048241048241448241048241048241048241048205058249068201048249048281048249048a010682490482010482490682810c8249048201048249048281049249048211049a49068a890c924904820b049249148219049249048e0904924916820904924904021b2492490402892492490422092492490602092492490502092c92490c02892c924b1446092492490d0a492492494402492c92490412492492490412492492690412c924d24d0412492492490c124b249248069249249248d4d24924d248049a4d249248169249a49248049249249248049249269248049249a6d24d04924924d269a496cd24924964924d24da4924b2cba59249249e49a4f24b2492c92c92496492592ed6d926924d3c9,
     none⟩,
   ⟨[(37, 1), (5, 1), (2, 5)], .bits 0x81010840008420004010242408020214210002108001084040842400421204202a03120421800210e081086088842c40421004210a02120421000a108105085042842024421600212b02308529090210c00908d40384204042103225080a10852909529081014a40a38422a4421042310800108421984290e529486080846210c2340221881010c4210842108c21084010846200423000611c01108530086210ac21084010a42248463062711e0410c6200842908c31486690a43a18c6100463088410ce201c42906421484210a52208623944230a0238a7281c66944c310a4250a4278b4293046b08221085310c539026a148121985772842114625083e50956b3942909c250e0e50866918c2109427ae0f38ac792842908e33a87230a6050846108c318c0652a6a52cc2308e27ca76b185373dc2968625daf61494b91a4634ccad28e356e4298e4,
     none⟩,
   ⟨[(19, 1), (11, 1), (2, 5)], .bits 0x200013080002028020020080560000200000000000106020061140202000982a0042008100012408040106201050010800030289e80005200082ca005000040898002028044150024010222206408401580214800110042000000808300000290102540807000260104054480a012a8906400409070448a20192440000024481c1000582020140802000810980000220404292010010110030401e80121101804002080084410409412240c0080461285084118202464440040620295400020106010a0110120201c01041810041020018224c021001420810b01000000580201100624060405401011106180400024010044802485090000800018000085120160201c0002c468140a63208049410c848004400080c022050400020102350218408a0285828020002514009002898a0c080446026804402900a01684598002445104040000404c0b,
     none⟩,
   ⟨[(79, 1), (11, 1), (2, 3)], .bits 0xa04080c04220000080a22400040042000c0004008020000000400084052805408100008080082004084422008000400000000a0c0420000100400022022022084400000000004882000005400501040004800540000902000200a104800140020c46a14300024000000020000320a1000108840000000440014824400040000082040000000420400003000020840021012100000000802200010603c0000a0100000702008e01208409080041040305600001a0840200020101c0200402800041084800000480050008000000004002404029200000000045400240054408010080400400220b4041800010400040200100a004003000000041000100000008a1000082040804042200001000021400000001605803100200815930800000198100c00838a8000068040004010049000080006031080011086000504025044001030002020000480,
     none⟩,
   ⟨[(23, 1), (17, 1), (2, 4)], .bits 0x80824001402080020001404080a0004240208280000000a0824001600080824001048000c04141608084c00141600282c041040002c4010044a000800063408284c541418000828102058002c2010104008004000000020281400c0000c4404104808248010e480286c0004ac081c2c042410882c64007088a004d0146c8024601034808028e404e480286c2014e840282cd41475885de4056064a038c815b890886960118040a0a81050b0280431048804982cc9046000096951d4508809459098490429e210b7c898b95d70cc3039312db896c92bc0b7e1d96078505e50a31950813f898c69e021a0c0d960dde1e6b9cf793d89c8d02aed4e61f89cb5640ca4e2d9d585efd1a4295644e1e853d8513d24edd3a16129b25373cb35bdc2f2b521e39b618c520adb69b46ff6032fc29ae77d2fb7fd4f26b53844d3a099dffdee32b4e656b47ff69b37,
     none⟩,
   ⟨[(107, 1), (2, 6)], .bits 0x10061000803281a22002ab601225020780000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004160400801214a082043000009c0100300844a24001028906111010620b002608552a004201504c4c12220000220140801801e0200200718208109231a31900200f806820000100434519c8420000088001023100128000210022505500880a4807021087200183060120010062000470680000326009300009400600820c810b004050204c10803328023c69500240042185418102200c31428a0,
     none⟩,
   ⟨[(53, 1), (7, 1), (2, 4)], .bits 0x810004001121008100040010200081000400102004810024009020008100240010211081002400102020800284001020208100050011200080020400102010811024201020008082840410200081002520100022a00284221020608110240010222080028420103060814205001020008003440010205091060400306080800244011000409102050e10e000808344001800408502040c106080800314105404608102840a102083860784001010408102870c10200180824c00100040810a840c10204081024c1000016181060608102042c586140011014481b3040a106041a10264001321c8a38ac30830686081020400586041a182c0283070509102442056a0c181060008b062409b23940051b040a112041a14e0d09106542910284085130418b06070910224081f23489146658910644081234518992c4881020e0a142440e1c2049812605,
     none⟩,
   ⟨[(109, 1), (2, 6)], .bits 0x1019020000000840020000000008080002000000004000a80000000004008438c00010000000086012000000000000000000040000881000000104000000000080000010404200400000000ac1040490000000000044000000010008a000080850000000004100018002020000011900020020080000000000281000000008000001000000010000202000000000050020a18008424104400000c40420000800004008004441072000004040848000002008000042000128200800008001121c00890004000000000008210048004004010000000102402000208008002802040060044820c0000478800000000042240800002cc0400940110080000604cc000000000002010000000041084100040004000008800200024010d200516400001aa0c004212000102400e0820000510000008000110690000200000816000000010000a000010,
     none⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem range8Dense3_valid : range8Dense3.all (validBase 38000001 63000000 2629) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def range8Dense4 : List Base :=
  [⟨[(67, 1), (5, 1), (2, 4)], .all,
     some 0xa04a1044308101024001050000d630a06a00d2b18042021401812b1a021109420092258942524230002300d4208841420204a003080001886140d4010063008410080b0056302522128401004b5284a08460004601886110c2800009500614200350c201882302c20129285016048d6048442508024096a5094008c000890250c221a4080812202c080002a1850350428188225050a00c0918c014884a1004810c4812821180011006a180000a1010054018500021630a06a004231040248040581295a12910942009225a94212003000234094300861000204a8030810012c6140c410a462081494280b0044b405221084012449108424046000468128601092040409501414000318c081a8230a86100928101600ad684804250802008625094808c0008d0210c22104080800a00c2840163185031044158c225050202c0918d094884a1000112c4a10921180011806a184424a101025405800800c630806208c291844a4a040180221a12910802009001a942524230000100d0308869420200880a0a1005ac2140c411a56308949028030242b4042212800124431284a00060004681084110d2000401501610000b58c281a8020ac6110800501600a0684a44010802488201094900c0008c0350c221010008028008204016b180035046158c025250200c0112d0908840100491254212921180011804a184430a101020401040800d430206a0890b1840a0a1405802218021108420090258842104230002300d4008849420004a80a0a0001ac6000d4010523088414080b0216342422128401240b5284a48460000401a86110c2840409100210200958c201a82048c41128285016008c680a442508020896a5090908c0008c03108021a5080812200c200004a184035006858c201210a02c015a901488021004812d0a10901180011⟩,
   ⟨[(83, 1), (11, 1), (3, 1), (2, 1)], .bits 0x240041248201049208009049208041248200241248201049208009049208041248200041248200049248001049208001249200041248200049248201049209001249208041248240241248201049209009049208041248240241248201049209009049208041249240241248201049249009049208041249248241248241049248209049209049249208241248241249248209049209049249208241248240249248201049249009249208041249240249248201049249209249209041249248241248241249249209049209049249248241248241249249209049209049249248241249241249249209049249049249248241249249249249249049249249249209249249249249248249249249249249209249249249249248241249249209249249049249248249249241249249209249249249249249249249249249249249249249249249249,
     none⟩,
   ⟨[(29, 1), (7, 2), (2, 2)], .all,
     some 0x2042418102221881020080002c00a000c509122c08a00041cb0408483020400310205090000588140008a002458114000c3160810906040880620008130000b1028103942440b0228041042c102120e081100c40814040001600502040808906045400208582042610102001881128480002c40a040c501122c18a000400b040a483020440311205090000588940818a1224542140008316081090604088072040a120000a1028103142448b0628001062c1021004081110c408142400016205020628489160c500020a582042418102201881028480002c408040c509122c18a0006189040848302000031020109800048814081ca0224483140208312081010704088062040a12000091028103142448a062a0010624102130c081100c408942400014005020620480160c500020c582052418102201889028480002444a040c409122e18a00041090408482020440390205090000588140818a1224583140008216081090604088862040a120000b1028103102448b0628001072c102120c081100c4080424000162050006284891604500030c5820000181022018800284c0002c40a040a509102c08a010418b0408482820440310205090000580140818a12245831500082160810986040880420442120000b1028103142448b0228001062c102820c081100c448142400016225020628409170c5000204582042418102001c81028480002c00a040c101122818a000418b0408483020444310205090000508140810a1224583140008396081090404088062040a120000b0028102142448b0608001842c1021208081100c4081426000160050207084891608500820c58204241c102201801028480002c40a040c509122c18a800418b04084c3020440310225090000088140818a12245831400083120814806040800622402120000b0128101140448b8628001062c1021208080100e0001024000162050202284891604500020c48⟩,
   ⟨[(71, 1), (5, 1), (2, 4)], .all,
     some 0xa042185281a001424004a0400202000c680a8020884000800584231ad01084400006b000010084208820104084204342403000604890108c004040818c415080110140400031a4435a020189200044018400400411040b40800100690802800901021081800048001588620082a42800005630846340003124001840a0840810c22000610040a10d2000c001a82040403000080006350c40004421014002c2918c60484220880a180010810208040000280800a1a0280800212400484600212000522108400890a0280118c231ac0108c491014b00c2102841088004a14940803085000004a0880048c00024081ad42108001284010022084231810108820005600842010061004020a920008600804800c491012118008080034a84a1080a0000a0006108c2b0242110040484090840a00c00001085250800c0940d001802002522000090006150c42105405004008c6908c68084620800348020080421844102c024a148084201a003504480a4400002040462108420880a0080018d2008c0908c491012300c200000308820085410280148103400620800908c000000008c4300841509405000b18421180211890202d205840050861100010a128508610a0600054910029180084810318068100221200a0046348c6900402124404ac030840200c22080295040250929409001212200423001010200a108421054a5014008c4118d68484424800048161081401844000d22481421a4001800310448084600012000c4a188420a84202801185231a90800441000010242102003088001a44102942084034000a48109488004240008c025004050000500291a463581011892202c201802010860104014a128520494204000c000012918000080011880210000108020046248042424231040018c030800a10c02080611210250c0100d000090242521001090002b00d420044a4000000c6018d40480604880b1806108000184410050a0⟩,
   ⟨[(107, 1), (7, 1), (2, 3)], .bits 0x800004081000488000840810004080800408100040000004081000408000040800004080000408000040c000840c00000000000408002040802004080828400000044800204000008408002040800004080020488002040800204000020408002040800204080020408002040800204040020408002040800204080020408c020408002042802204080028408882040804224080022408002440c002042800224080420408000442c002240080204084022408102040c8020408102040000284881020408002040890282080020048102042900204000028408002000a1020400002640c102040000204180028400b4804081129421306041912404001064408106042030274084020410502040810204080020408112040810204883020419103044811204041028c0c30244c814a044c102042e132042810285041860c0934a450a106050910204,
     none⟩,
   ⟨[(13, 1), (2, 9)], .bits 0x10000404900400040108221284503000000004008000204000000c00433134010000042050001004060001a0082000020002401480000080000000880000400004082000900148048400002180000c000020040000020000000000021120012010022104005009044c8200000000a22200020001080000041010000084001024c10000000020001500080040208200108440034111049c0000a014320000840000108408421120002418201400800680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002400000013100800108000880a048040020080000000100010080010800d10080400209000000014000000071915800210104288010002000000000001000088040400a4220210800000,
     none⟩,
   ⟨[(19, 1), (11, 1), (3, 1), (2, 3)], .all,
     some 0x194126886ca4000ca09344165804045049a2122d00030824d10c948101941248804b40808809344365a00861049801b0d00400824d10d94802184126886cb4000c209340225a00865049a0192902432824c00d948001841268044a4090ca0134434520486504922190d02032824d00d92800194126886804090ca09344165804045049a21a2d00030824d10496810194124884cb40808a09344165200041049001a2d00430824d10d94812194124886c34080ca09344365a00865049a00b2900022824d10990800184106886cb4010ca09240345204025049a2112902432824d00d968001941268868240908a09344305a04865049a21b0d02030824d00816810194126884cb4000ca09344165a0404504922122d00030824d10d80812194124886434080c809344365a00861049801b0c00420824510d94802184126886cb4000ca09240245a00065049a0112902432824800d94800184124806ca4090ca09344345204865049a2190d02032824d00d96810194126886ca4010ca09344165804005049a2122d00030824d10c96810194124804cb40808809344161a00041049801b0d00430824910d94812194126886c34000c209340265a00865049a00b2900422824d10d94800104126804ca4090ca0924034120486504922190d02432824d00d968001941268868240908a09344345a04845049a21a2d00030824910c96810114124884cb4080ca09344125a0404504900182d00430824d10d94812194124886c34080c809344365a00861049a00b2900422824d10d94802184126886cb40108a09240345204064049a0112902432824c00d84800194126886c24090ca09344305a04865049a21b0d02032824d00d9681⟩,
   ⟨[(41, 1), (11, 1), (2, 4)], .bits 0x1000000006000111000000001010000000000010000820003600004050000000000000000000100800010d100000000010000000000001801200400000000020040000800000040800000020000000004000100000020040100000002000000000000080180040400a00002000400000000000a000000000000000000000000200001040000000000088010000000100000000000002202042001000000001000200000000010000000000000000000800000008000000000001000040060820000042000040102100b200010000010101000000080000020000004000000200084100040000000000e0000000020000000000300090100000060150008402082000420000c00010200100400100010402000200002000000080100200a000100080800811000000010800001000000080000000000000060200000000800000001008080201,
     none⟩,
   ⟨[(17, 2), (5, 1), (2, 2)], .bits 0x80a0080a008020080a0884a0a842008420884000842088420884204a42048420c84204a420c8420c2460084204a422ca420c8040c8440c8440484408840008400084004840048400c8440c8400c8440c8440c044088400484008840048040884408844048400c84000840008400084404844048400484084844848448c04000840048400484404804048440c8400484488844808419485494851948558cc451c840948549c8449c44198c419094890d5194d1c1495c1895d1485c94c54baa6332f5796a7634d67a6c561ef723ef5796a7694763b2f4716b4234b52b6e063696714bf613af698af49bec3bac56b2957b1ef7a7df616d629fb47378d69e76738f4797be2bcf53b4f1b3f86e38bde13afeb1efcbbf6bb3c429a8f6b0d568ad771b94293946baaee12f6fb2e6fb4fca7cb5a5ef6b5ed7bd6a625ee7adabf2fae4a73ed7f2fd7b2df377d7,
     none⟩,
   ⟨[(31, 1), (13, 1), (2, 4)], .bits 0x200000080048008000800004010000000100200000190490042001400008000000000104200401200020051000000011008000000100204c000000000080202401050160000000000004008201000110800804c000000000a100000401a0000400022408002000100101008004000500100001001001010000140006a006000c040200100080000d000201080000000811018020008080000000048814000008100604000010220180000122040c00024200000806a4741101100400461211002000000020804100400801012090150304008001004200000062004681900024011202000500040403003200104410402001001042408100000044276000000500c000230180321402150090801001a42600014808480182600e658402048112360a4c82520634844042400d02022c0484028618200084481080500200464000120541c422c,
     none⟩,
   ⟨[(113, 1), (3, 1), (2, 4)], .bits 0x1249249200001249249200001249249200001249249200001249249200001249249240001249249240001249249240001249249240001249249240001249249240001249249240001249249248001249249248001249249248001249249268001249249248001249249248001249249248001249249249001249249249001249249249001249249249001249249249001249249249001249249249001249249249201249249249201249249249201249249249201249249249201269249249201249249249201249249249241240000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001249240249249249240249249249240249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249,
     none⟩,
   ⟨[(103, 1), (7, 1), (2, 3)], .all,
     some 0x1112808202280000000040830814212000021404100830e083912a4000008588000010294285421504009130410200280081128583010000a022050011240c3102650211084000408083060c181060840290080811008489100e0891000501110000010000019408009002210a0008041830c04892200030008440100a10a942800a00024839008100142810892280808402401110a0080124188112a00906220021406083042e083142004884044080224480140248a022818a8002000000008a0408480122a4010200083850800b92001801620000030854a120a5000104188000a00a142844b162a00201000881700408930a409950840213000020004083150008a10080420020001122440a8322101140a1000200000010410206000091108081000018306201c900081031002003850840b050a000902e002040050a102058b160000096044098022409030000a84221898008100040408b820c108052010012201891020141932808a02280018020000012810312024c894001800308083112c080060a1880120182842858291000091520102800840a100c58b810804b02021c011224839020142030c48004280430408541042a402120a009100c48810280c9940400391000c01002001900a1810124542020c00103020889624003002c400900c002142e04a820008a92081401420508102c5c08400081112c00893021c0132800984240021400183060808214201090400088002040812044c802281c88004008000200a050c08090080010002081070e40b10001829022048050a00a1408101012050900080021428009140c002002c0809000408930800990084c2010010a0208083120000a900a4828224403122000a0024501140c500000040001005028424049102008300061838500589000c14b1000402052a50b04280809208480000000a102210b1400000140004a0020481862048a04241090008501060818b020054805060411000189122058⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem range8Dense4_valid : range8Dense4.all (validBase 38000001 63000000 2629) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def range8Dense5 : List Base :=
  [⟨[(113, 1), (2, 6)], .list [3, 16, 50, 51, 88, 102, 121, 130, 143, 149, 155, 160, 204, 209, 217, 271, 281, 286, 308, 314, 315, 349, 351, 358, 371, 402, 446, 463, 485, 489, 495, 524, 526, 537, 548, 552, 567, 582, 591, 592, 596, 599, 613, 642, 675, 676, 710, 720, 748, 753, 765, 769, 780, 788, 792, 801, 875, 963, 974, 987, 1034, 1042, 1052, 1058, 1127, 1213, 1279, 1304, 1305, 1312, 1318, 1319, 1324, 1354, 1368, 1376, 1399, 1422, 1444, 1512, 1559, 1561, 1599, 1625, 1682, 1687, 1692, 1702, 1763, 1764, 1813, 1839, 1880, 1896, 1905, 1918, 1934, 1969, 1999, 2005, 2017, 2024, 2073, 2085, 2086, 2091, 2111, 2121, 2144, 2219, 2312, 2389, 2420, 2451, 2481, 2489, 2612, 2627],
     none⟩,
   ⟨[(19, 1), (5, 1), (2, 6)], .bits 0x210000008080000000042000021800010002000421084000000000021284000042108001180000082108001084010000008400000a00002128000004200c00108420004240840008021000220840008820080010800000401084000842100000084200842008000004220042108001084250000008200084210800008000004408840110001004210440009400080200840008420008000808100400084014002180021080080050500022084210002008502000210842008400080210000180421084650840110420400690248100520094215002000121004210c400086290900019401884210000108420080030020004001801010842308420004200003100420084810000008520084a008021084200060180401004210242108400084214a4300002108020084234a4210006108520984200c4290822108540084210a4210962108429084,
     none⟩,
   ⟨[(29, 1), (11, 1), (5, 1), (2, 2)], .bits 0x10002000000004000004000001000000000000001000000042000000000200000000000004210000100400000000000000401000200000100001004010000000420000200042000001004210040000000004010000000400000000000000400004000000100020004000000000020000010040000000004210040100020004000800008401004000042100400004200802108020000000002000420000000842008400004200800108000000210002000400000200842000081004200000100021000210000000021080200800100020004010800108400080010040000521000210002008021000010840100000000000000000000000010000108020080210800008020084000040000401080000840000420080010004108400000010800100400000210001100011002000000000021080210040000c200000108420004200000100020000,
     none⟩,
   ⟨[(13, 1), (3, 1), (2, 7)], .all,
     some 0x6120084824c34412904d84c824208b0990424136122014820c24410904186c825208b0d904a40361b2014820c26412904184c005201b0d104a40361b2094826c34410904d86c825209b0d10424136132094824836412904984880520930d80424126132084826c34010904d868021209a09804a41261a2084824c36010904d848025208b0d104a41361a2094826824410904d868821209309104a4034132094824c26410904d068821209309904a4136122094826c364129049068825209b0d900a41341b2094824c36410904d86c825209b09004a41261b2084822c36412904986c80520930d104a4124122084826c36410900906c82520830d904a4136122094826c26402904d86c825209b0d104241341b20948228264109049868825209a0d904241161a2094826c36012900586c821209309904a41361b2090826c24412904586882520130d104a41041b2084826836412904d848821201b0910424126122084806c34002904d868821209b0990424114122014826c264129041848025209a09904a41261a2094806c24412104d86c021209a09104a41141a0094822c26412104984882520830d104a4136132094826c24412900906c82520930d904a4024130084824c34412904d04c825209b0d904841061a20848228344029049868825209b0d104a41361a2094824c24012900d84c825209209004a4106122094826834412904d04882520820d904a4136122094804824412904d048821208b09904241161b0094826c24012904d848821209b09100240261b20808048344029045848825209309104a4136120094826c34412904584c821209309104841261b2094824c244109049848825201a0d0042412⟩,
   ⟨[(17, 1), (11, 1), (7, 1), (2, 2)], .all,
     some 0xa140418091025c89226481120a18214280c1002204b11244c9022414384281010602440970a489100c402870850a020c048802e5491324189050e10a140618091005ca0226403120a1c01420043002004b95244c80624143042850184024400420489920c4820700508030c04880265091324189050c00a100418091005c88226481120818214280c3002200b10044c1062410304205010602400972a489100c48286085020204048812c5491324189050e10a140618091005ca9224403100a1c014200c3012204b95244890624141842850184004001720489920c4828600508030c04880261491324189050c00a040418091005c8122648112081c214280c3012200b94044c9062414304205010600440962a489120c482860850a0304048810c5491324189050e10a140618091025ca9224403100a1c014280c3012200b95244c90624143842850184004001728089920c4828700508010c048010e5491324189050c00a14061009100508122648312081c214280c3012200994244c806241430428501060244097220899204482060850a030c008812c4491324189040c10a140418090025ca9224403120a1821408083012204b95244c90624142842850186024401728489900c4028700508030c008012e5491320189050e10a14061001100140122648312081c014200c30122009952448906241430028401060244017200899204482050850a030c048802e401130418904081081404180100258a9224483120a1821408081012204b15240c9062414384285018602440172a489100c402870050a030c048812e5411224189050610a140610010005ca0226483120a18014200c3012004185244c906241430028101860244015204899204482070850a030c04880265011324189050c10⟩,
   ⟨[(29, 1), (3, 1), (2, 6)], .bits 0x1049041240048001208248209208248009000241049041241049041200048209208248209208240009041241049041241049041208048209208248209208241009041241049041241048241208248209208248209048241049041241049041249048241208248209208249209048041049041241049241209048249208248209248241209049241049041249049241209248249208249209248241201049241049241249048241209248249248249209048241249049249049241249048249209249249248049209048241249249249049241209048249249249249248241209049249249249249048241209249249249249249248241209249249249249249048241249249249249249249048249249249249249249209049249249249249249249249248249249249249249249249049249249249249249249249249249249249249249249249249,
     none⟩,
   ⟨[(83, 1), (11, 1), (2, 3)], .list [8, 28, 165, 257, 310, 335, 410, 425, 445, 453, 457, 517, 521, 539, 567, 600, 621, 624, 647, 666, 688, 702, 724, 738, 773, 797, 821, 837, 846, 848, 864, 875, 905, 920, 924, 1000, 1002, 1017, 1026, 1139, 1172, 1177, 1205, 1215, 1218, 1237, 1255, 1273, 1289, 1321, 1354, 1373, 1392, 1396, 1519, 1601, 1607, 1631, 1739, 1751, 1760, 1892, 1967, 2048, 2080, 2096, 2111, 2143, 2191, 2210, 2236, 2244, 2305, 2370, 2429, 2451, 2485],
     none⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem range8Dense5_valid : range8Dense5.all (validBase 38000001 63000000 2629) = true := by
  decide +kernel

private def range8Dense : List Base := range8Dense1 ++ range8Dense2 ++ range8Dense3 ++ range8Dense4 ++ range8Dense5

private theorem range8Dense_valid : range8Dense.all (validBase 38000001 63000000 2629) = true := by
  simp [range8Dense, range8Dense1_valid, range8Dense2_valid, range8Dense3_valid, range8Dense4_valid, range8Dense5_valid]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def range8Tail1 : List Base :=
  [⟨[(5, 1), (3, 3), (2, 5)], .all, none⟩,
   ⟨[(7, 1), (3, 4), (2, 3)], .all, none⟩,
   ⟨[(19, 1), (5, 1), (3, 1), (2, 4)], .all, none⟩,
   ⟨[(11, 1), (7, 1), (5, 1), (3, 1), (2, 2)], .all, none⟩,
   ⟨[(7, 2), (3, 1), (2, 5)], .all, none⟩,
   ⟨[(79, 1), (5, 1), (3, 1), (2, 2)], .all, none⟩,
   ⟨[(5, 2), (3, 1), (2, 6)], .all, none⟩,
   ⟨[(67, 1), (3, 2), (2, 3)], .all, none⟩,
   ⟨[(5, 1), (3, 5), (2, 2)], .all, none⟩,
   ⟨[(29, 1), (7, 1), (3, 1), (2, 3)], .all, none⟩,
   ⟨[(17, 1), (3, 2), (2, 5)], .all, none⟩,
   ⟨[(13, 1), (7, 1), (3, 3), (2, 1)], .all, none⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem range8Tail1_valid : range8Tail1.all (validBase 38000001 63000000 2629) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def range8Tail2 : List Base :=
  [⟨[(41, 1), (5, 1), (3, 1), (2, 3)], .all, none⟩,
   ⟨[(59, 1), (7, 1), (3, 1), (2, 2)], .all, none⟩,
   ⟨[(23, 1), (3, 3), (2, 3)], .all, none⟩,
   ⟨[(83, 1), (5, 1), (3, 1), (2, 2)], .all, none⟩,
   ⟨[(47, 1), (3, 3), (2, 2)], .all, none⟩,
   ⟨[(11, 2), (7, 1), (3, 1), (2, 1)], .all, none⟩,
   ⟨[(71, 1), (3, 2), (2, 3)], .all, none⟩,
   ⟨[(61, 1), (7, 1), (3, 1), (2, 2)], .all, none⟩,
   ⟨[(43, 1), (5, 1), (3, 1), (2, 3)], .all, none⟩,
   ⟨[(37, 1), (7, 1), (5, 1), (2, 2)], .all, none⟩,
   ⟨[(3, 4), (2, 6)], .all, none⟩,
   ⟨[(13, 1), (5, 2), (2, 4)], .all, none⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem range8Tail2_valid : range8Tail2.all (validBase 38000001 63000000 2629) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def range8Tail3 : List Base :=
  [⟨[(31, 1), (7, 1), (3, 1), (2, 3)], .all, none⟩,
   ⟨[(29, 1), (5, 1), (3, 2), (2, 2)], .all, none⟩,
   ⟨[(23, 1), (19, 1), (3, 1), (2, 2)], .all, none⟩,
   ⟨[(73, 1), (3, 2), (2, 3)], .all, none⟩,
   ⟨[(11, 1), (5, 1), (3, 1), (2, 5)], .all, none⟩,
   ⟨[(17, 1), (13, 1), (3, 1), (2, 3)], .all, none⟩,
   ⟨[(19, 1), (7, 1), (5, 1), (2, 3)], .all, none⟩,
   ⟨[(37, 1), (3, 2), (2, 4)], .all, none⟩,
   ⟨[(11, 1), (3, 5), (2, 1)], .all, none⟩,
   ⟨[(41, 1), (11, 1), (3, 1), (2, 2)], .all, none⟩,
   ⟨[(17, 1), (5, 1), (2, 6)], .all, none⟩,
   ⟨[(7, 1), (5, 2), (2, 5)], .all, none⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem range8Tail3_valid : range8Tail3.all (validBase 38000001 63000000 2629) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def range8Tail4 : List Base :=
  [⟨[(59, 1), (3, 1), (2, 5)], .all, none⟩,
   ⟨[(43, 1), (11, 1), (3, 1), (2, 2)], .all, none⟩,
   ⟨[(73, 1), (13, 1), (3, 1), (2, 1)], .all, none⟩,
   ⟨[(13, 1), (11, 1), (5, 1), (2, 3)], .all, none⟩,
   ⟨[(41, 1), (7, 1), (5, 1), (2, 2)], .all, none⟩,
   ⟨[(11, 2), (3, 1), (2, 4)], .all, none⟩,
   ⟨[(13, 1), (7, 1), (2, 6)], .all, none⟩,
   ⟨[(19, 1), (11, 1), (7, 1), (2, 2)], .all, none⟩,
   ⟨[(61, 1), (3, 1), (2, 5)], .all, none⟩,
   ⟨[(89, 1), (11, 1), (3, 1), (2, 1)], .all, none⟩,
   ⟨[(59, 1), (5, 2), (2, 2)], .all, none⟩,
   ⟨[(29, 1), (17, 1), (3, 1), (2, 2)], .all, none⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem range8Tail4_valid : range8Tail4.all (validBase 38000001 63000000 2629) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def range8Tail5 : List Base :=
  [⟨[(31, 1), (3, 1), (2, 6)], .all, none⟩,
   ⟨[(23, 1), (13, 1), (5, 1), (2, 2)], .all, none⟩,
   ⟨[(43, 1), (7, 1), (5, 1), (2, 2)], .all, none⟩,
   ⟨[(23, 1), (11, 1), (3, 1), (2, 3)], .all, none⟩,
   ⟨[(31, 1), (7, 2), (2, 2)], .all, none⟩,
   ⟨[(61, 1), (5, 2), (2, 2)], .all, none⟩,
   ⟨[(109, 1), (7, 1), (2, 3)], .all, none⟩,
   ⟨[(3, 1), (2, 11)], .all, none⟩,
   ⟨[(11, 1), (7, 1), (5, 1), (2, 4)], .all, none⟩,
   ⟨[(17, 1), (13, 1), (7, 1), (2, 2)], .all, none⟩,
   ⟨[(31, 1), (5, 2), (2, 3)], .all, none⟩,
   ⟨[(47, 1), (11, 1), (3, 1), (2, 2)], .all, none⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem range8Tail5_valid : range8Tail5.all (validBase 38000001 63000000 2629) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def range8Tail6 : List Base :=
  [⟨[(7, 2), (2, 7)], .all, none⟩,
   ⟨[(79, 1), (5, 1), (2, 4)], .all, none⟩,
   ⟨[(113, 1), (7, 1), (2, 3)], .all, none⟩,
   ⟨[(5, 2), (2, 8)], .all, none⟩,
   ⟨[(67, 1), (3, 1), (2, 5)], .all, none⟩,
   ⟨[(19, 1), (17, 1), (5, 1), (2, 2)], .all, none⟩,
   ⟨[(29, 1), (7, 1), (2, 5)], .all, none⟩,
   ⟨[(41, 1), (5, 1), (2, 5)], .all, none⟩,
   ⟨[(59, 1), (7, 1), (2, 4)], .all, none⟩,
   ⟨[(83, 1), (5, 1), (2, 4)], .all, none⟩,
   ⟨[(11, 2), (7, 1), (2, 3)], .all, none⟩,
   ⟨[(71, 1), (3, 1), (2, 5)], .all, none⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem range8Tail6_valid : range8Tail6.all (validBase 38000001 63000000 2629) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def range8Tail7 : List Base :=
  [⟨[(31, 1), (11, 1), (5, 1), (2, 2)], .all, none⟩,
   ⟨[(61, 1), (7, 1), (2, 4)], .all, none⟩,
   ⟨[(43, 1), (5, 1), (2, 5)], .all, none⟩,
   ⟨[(31, 1), (7, 1), (2, 5)], .all, none⟩,
   ⟨[(67, 1), (13, 1), (2, 3)], .all, none⟩,
   ⟨[(23, 1), (19, 1), (2, 4)], .all, none⟩,
   ⟨[(11, 1), (5, 1), (2, 7)], .all, none⟩,
   ⟨[(17, 1), (13, 1), (2, 5)], .all, none⟩,
   ⟨[(23, 1), (11, 1), (7, 1), (2, 2)], .all, none⟩,
   ⟨[(89, 1), (5, 1), (2, 4)], .all, none⟩,
   ⟨[(7, 1), (2, 10)], .all, none⟩,
   ⟨[(71, 1), (13, 1), (2, 3)], .all, none⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem range8Tail7_valid : range8Tail7.all (validBase 38000001 63000000 2629) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def range8Tail8 : List Base :=
  [⟨[(29, 1), (2, 8)], .all, none⟩,
   ⟨[(59, 1), (2, 7)], .all, none⟩,
   ⟨[(43, 1), (11, 1), (2, 4)], .all, none⟩,
   ⟨[(73, 1), (13, 1), (2, 3)], .all, none⟩,
   ⟨[(29, 1), (11, 1), (3, 1), (2, 3)], .all, none⟩,
   ⟨[(11, 2), (2, 6)], .all, none⟩,
   ⟨[(61, 1), (2, 7)], .all, none⟩,
   ⟨[(89, 1), (11, 1), (2, 3)], .all, none⟩,
   ⟨[(29, 1), (17, 1), (2, 4)], .all, none⟩,
   ⟨[(31, 1), (2, 8)], .all, none⟩,
   ⟨[(23, 1), (11, 1), (2, 5)], .all, none⟩,
   ⟨[(127, 1), (2, 6)], .all, none⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem range8Tail8_valid : range8Tail8.all (validBase 38000001 63000000 2629) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def range8Tail9 : List Base :=
  [⟨[(2, 13)], .all, none⟩,
   ⟨[(47, 1), (11, 1), (2, 4)], .all, none⟩,
   ⟨[(97, 1), (11, 1), (2, 3)], .all, none⟩,
   ⟨[(67, 1), (2, 7)], .all, none⟩,
   ⟨[(17, 1), (2, 9)], .all, none⟩,
   ⟨[(29, 1), (19, 1), (2, 4)], .all, none⟩,
   ⟨[(101, 1), (11, 1), (2, 3)], .all, none⟩,
   ⟨[(103, 1), (11, 1), (2, 3)], .all, none⟩,
   ⟨[(71, 1), (2, 7)], .all, none⟩,
   ⟨[(53, 1), (11, 1), (2, 4)], .all, none⟩,
   ⟨[(107, 1), (11, 1), (2, 3)], .all, none⟩,
   ⟨[(113, 1), (11, 1), (2, 3)], .all, none⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem range8Tail9_valid : range8Tail9.all (validBase 38000001 63000000 2629) = true := by
  decide +kernel

private def range8Tail : List Base := range8Tail1 ++ range8Tail2 ++ range8Tail3 ++ range8Tail4 ++ range8Tail5 ++ range8Tail6 ++ range8Tail7 ++ range8Tail8 ++ range8Tail9

private theorem range8Tail_valid : range8Tail.all (validBase 38000001 63000000 2629) = true := by
  simp [range8Tail, range8Tail1_valid, range8Tail2_valid, range8Tail3_valid, range8Tail4_valid, range8Tail5_valid, range8Tail6_valid, range8Tail7_valid, range8Tail8_valid, range8Tail9_valid]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def range8Sparse1 : List SparseBlock :=
  [(0, [14513596463]),
   (16384, [2442387983]),
   (49152, [15203440968]),
   (65536, [1148250075]),
   (81920, [6389150111, 10924107205]),
   (98304, [2408757511]),
   (147456, [13847515253]),
   (163840, [668144228, 5109888935]),
   (196608, [6542349280, 8133898823]),
   (212992, [5113198729]),
   (229376, [4038066408]),
   (262144, [5391808350]),
   (278528, [3083875444, 8833346065]),
   (294912, [11515557069]),
   (311296, [2751484690]),
   (327680, [10461643999]),
   (376832, [6713202989, 9176265315]),
   (393216, [804429952, 11298754667]),
   (425984, [1129629764, 2777850271, 6178457170]),
   (442368, [14683387163]),
   (491520, [11293280389]),
   (507904, [17032222024]),
   (524288, [6868279470]),
   (540672, [12125981177, 14564016204, 16091478550]),
   (573440, [824403350, 5983519942, 7943152027, 8549097711]),
   (622592, [8525197654, 11557549021]),
   (638976, [11776807259]),
   (655360, [6821128060]),
   (671744, [15367022779, 16957613186]),
   (704512, [13562455117]),
   (720896, [12418287427]),
   (737280, [5589005541, 9155193000]),
   (753664, [8894337366]),
   (770048, [16303302233]),
   (802816, [4160046080, 7047574831]),
   (819200, [16210077112]),
   (884736, [2138186896, 7130494834, 14989531680]),
   (901120, [8680458574]),
   (917504, [9231730658]),
   (933888, [3204636762]),
   (999424, [13530997137, 14307916007]),
   (1015808, [1950675369]),
   (1048576, [4760880793, 4873904682]),
   (1081344, [13346437169]),
   (1097728, [2193809721, 12530657374]),
   (1114112, [12410021507]),
   (1130496, [13239595510]),
   (1179648, [1660205152, 8933122160]),
   (1228800, [1682104954]),
   (1261568, [1308800098, 10291815211]),
   (1277952, [13054821654]),
   (1310720, [9355519494, 10702131901, 13397907775]),
   (1327104, [2503258968, 8262873258, 16307634362]),
   (1359872, [14722266225, 16040255567]),
   (1376256, [9606324351, 14995736055]),
   (1392640, [6780362789]),
   (1409024, [13482842406]),
   (1425408, [7322477323]),
   (1441792, [1552143338, 7559242239, 9301923179]),
   (1458176, [8591071748, 11148804970]),
   (1474560, [14329896982]),
   (1490944, [680880543, 1759713534]),
   (1507328, [14316523959]),
   (1572864, [10924205829]),
   (1605632, [3963834865]),
   (1638400, [9174086151]),
   (1654784, [11825168743, 13742638917]),
   (1671168, [2090956614, 2349099265, 6039032800]),
   (1753088, [9987940743, 11773469714, 15758194170]),
   (1802240, [14124415294]),
   (1818624, [12629394873, 15800084569]),
   (1835008, [6532737310]),
   (1851392, [11524942363]),
   (1884160, [1904526145]),
   (1933312, [6207822138, 7393827347, 9491855842]),
   (1949696, [14498939715]),
   (1966080, [8046035759, 11622605505]),
   (1982464, [3662928311, 12629196866, 12851443770, 15039746115]),
   (1998848, [2032395237, 2158282997, 7575053745]),
   (2015232, [14309217310]),
   (2048000, [7037359504, 9695404286]),
   (2064384, [7332700847, 8612177575]),
   (2113536, [9788629008, 13972496743]),
   (2129920, [13679915773]),
   (2146304, [2469616163]),
   (2195456, [12262143645]),
   (2211840, [2504097906, 3975475739, 11899463426, 13182885985, 15709025399]),
   (2293760, [218259561, 12780102761]),
   (2310144, [2682419134, 14233716078]),
   (2326528, [15239209284, 17161211958]),
   (2359296, [14100207712]),
   (2392064, [3737296962, 4055994665]),
   (2408448, [8687630263]),
   (2424832, [7497615829, 12898706932, 15506438034]),
   (2457600, [3886113493]),
   (2473984, [4113586480, 11360584470]),
   (2490368, [5206599524, 8481136698, 14520992890]),
   (2506752, [8131007477]),
   (2523136, [5515681922]),
   (2555904, [11157037610]),
   (2588672, [7798477799, 16342198796]),
   (2637824, [3844268165]),
   (2686976, [7858174510, 14118122833]),
   (2736128, [13202838608]),
   (2785280, [7210186650]),
   (2834432, [9937604868]),
   (2850816, [14523159974]),
   (2867200, [155542962, 2329142244]),
   (2899968, [1118975955, 11402446357, 11723367746]),
   (2916352, [13068620312]),
   (2932736, [2506127326, 14257656468]),
   (2949120, [3704791111]),
   (2965504, [2310297299, 12194284551, 12511953753])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem range8Sparse1_valid :
    range8Sparse1.all (sparseValid 38000001 0 range8Tail) = true := by
  decide +kernel

private def range8Extra1 : List Exception := []

private theorem range8Extra1_valid : range8Extra1.all (validException 38000001) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem range8Covered1 :
    Covered 38000001 0 3000000 2629 range8Dense range8Sparse1 range8Extra1 := by
  unfold Covered
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def range8Sparse2 : List SparseBlock :=
  [(32768, [14086866238]),
   (65536, [3452258658, 12664703518]),
   (81920, [10195560152]),
   (98304, [4135885162]),
   (114688, [6314713166]),
   (131072, [1711493129, 3775038842, 5074235968, 13816326618]),
   (212992, [15472013379]),
   (229376, [14802777943]),
   (245760, [5199093790, 12626217487]),
   (262144, [6031586017, 17098269990]),
   (294912, [7297212443, 9537995370]),
   (311296, [7258661829]),
   (327680, [2073240359, 8899488176]),
   (344064, [5428793404]),
   (360448, [11841782007, 11958102530]),
   (409600, [3395462669, 6874686226]),
   (425984, [11155003741]),
   (442368, [5049046024]),
   (458752, [10501739168]),
   (475136, [5266195517]),
   (491520, [14406481192]),
   (507904, [15770800882]),
   (524288, [1494398071]),
   (557056, [11368718806]),
   (573440, [16256133083]),
   (622592, [14049080557]),
   (655360, [1637003868, 7721010424]),
   (671744, [2724520878]),
   (688128, [2468645213, 16740882279]),
   (704512, [3760427262]),
   (720896, [12878975189]),
   (770048, [299188455, 2815649143, 9254920286, 17091044840]),
   (851968, [523403691, 10445054887]),
   (868352, [14256751337]),
   (884736, [5604811311]),
   (966656, [2059405497, 13880136439]),
   (983040, [721462305]),
   (1015808, [3979711971, 7741857947, 11755710691]),
   (1032192, [4789991729, 5173847117]),
   (1048576, [4857094346]),
   (1064960, [4750237757]),
   (1097728, [319062873, 13707081498]),
   (1114112, [10991362077]),
   (1130496, [6644916847]),
   (1146880, [8093090158]),
   (1212416, [1318236575, 12635431877]),
   (1228800, [653534299, 13035219296]),
   (1245184, [5786293246]),
   (1261568, [8352162151]),
   (1277952, [895838029]),
   (1294336, [12905234776, 13175530084]),
   (1310720, [2531265054]),
   (1376256, [6130100158]),
   (1409024, [1491388605, 6161433202]),
   (1441792, [15352423823]),
   (1474560, [11495629795, 15684747486]),
   (1490944, [10751070775]),
   (1507328, [2516754753]),
   (1523712, [6092386901, 15870247659]),
   (1589248, [11390739616]),
   (1605632, [4714463498]),
   (1638400, [16255166493]),
   (1654784, [862176941, 6993126215]),
   (1720320, [14431728240]),
   (1785856, [14434710206]),
   (1802240, [4800636037, 16853767807]),
   (1818624, [4846870654]),
   (1851392, [7264555401]),
   (1867776, [9710035721]),
   (1884160, [3332688373, 14122624642]),
   (1916928, [8586949735]),
   (1949696, [2758926443, 15279122216]),
   (1982464, [10090461728, 11697140131, 15066190081]),
   (2015232, [11607041364]),
   (2064384, [6346025449]),
   (2080768, [4926239781]),
   (2097152, [2919408122, 3739314013]),
   (2129920, [16730170595]),
   (2146304, [704819370]),
   (2179072, [16579388312]),
   (2195456, [3666876028, 15118557853]),
   (2228224, [1225021409]),
   (2277376, [4869587410, 15849607912]),
   (2293760, [5553484634]),
   (2310144, [5007139056]),
   (2342912, [10286692181]),
   (2359296, [14645847776]),
   (2375680, [15772729846]),
   (2392064, [15364051705]),
   (2408448, [16168327507]),
   (2424832, [10909431477]),
   (2457600, [13702940217, 14838641360]),
   (2473984, [7516353514, 9749935237]),
   (2506752, [251708874]),
   (2523136, [12751848396]),
   (2539520, [11343669398, 17021882943]),
   (2555904, [7517586287, 14538594071]),
   (2588672, [2233741814, 8157238456]),
   (2605056, [741566504]),
   (2637824, [5356126770]),
   (2670592, [3763561108, 7126297017]),
   (2736128, [16656978887]),
   (2752512, [5139317495, 7874020708, 14765310447]),
   (2768896, [15017736278]),
   (2785280, [7924185572]),
   (2801664, [2002875918, 2201285720]),
   (2850816, [13218370613, 13969473990]),
   (2883584, [10695571178, 15228753224]),
   (2932736, [547627829, 9327296512, 9659614214, 16952582272]),
   (2965504, [9255956563, 10005723437, 13952590102])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem range8Sparse2_valid :
    range8Sparse2.all (sparseValid 38000001 3000000 range8Tail) = true := by
  decide +kernel

private def range8Extra2 : List Exception := []

private theorem range8Extra2_valid : range8Extra2.all (validException 38000001) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem range8Covered2 :
    Covered 38000001 3000000 3000000 2629 range8Dense range8Sparse2 range8Extra2 := by
  unfold Covered
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def range8Sparse3 : List SparseBlock :=
  [(16384, [5642396356]),
   (49152, [6702658785]),
   (65536, [2297704800, 2797806802, 7736534262]),
   (98304, [4271125052, 12692137578]),
   (114688, [2709661770, 14512657313]),
   (131072, [11284072959, 14880479371]),
   (147456, [9565455318]),
   (180224, [15626929195]),
   (212992, [12555825829]),
   (327680, [975271766]),
   (344064, [3311563134]),
   (360448, [8541796758]),
   (409600, [14974891015]),
   (425984, [8386635725]),
   (442368, [16319276803]),
   (491520, [6115377434]),
   (524288, [8273443374]),
   (557056, [2826168192, 3225702697]),
   (589824, [165979774]),
   (606208, [16355959262]),
   (622592, [7488018172]),
   (655360, [7865542388]),
   (671744, [5178163757]),
   (688128, [4808864949]),
   (720896, [6351525599, 10204918385, 14769564215]),
   (753664, [11354257017]),
   (770048, [1551094192]),
   (786432, [14318494048, 15869322429]),
   (835584, [181686644]),
   (950272, [13694685586, 14650800434]),
   (966656, [5106583949]),
   (999424, [15188907863]),
   (1032192, [1015117642]),
   (1064960, [1432491181]),
   (1081344, [11789357168]),
   (1130496, [6753001642, 11842805918, 12762239723, 12879659528]),
   (1146880, [4096926968]),
   (1179648, [5022900590]),
   (1212416, [8075171439]),
   (1245184, [2829218869, 6824407682, 16509924812]),
   (1277952, [9348196696]),
   (1327104, [13227053645]),
   (1343488, [10212242120]),
   (1359872, [2061710638, 7125350099, 13986002549]),
   (1376256, [12515943617]),
   (1425408, [16312837252]),
   (1441792, [13310795854]),
   (1490944, [8644466825]),
   (1507328, [5164328468]),
   (1523712, [5060599829, 9380730533]),
   (1540096, [3528495575, 10662203722]),
   (1572864, [6542411131]),
   (1589248, [15843219415]),
   (1605632, [662702026, 4193620091, 10115615136, 11545126166]),
   (1703936, [15319868869]),
   (1720320, [9786512188, 12956559337]),
   (1736704, [1011173865]),
   (1818624, [4620166798, 10896005520]),
   (1835008, [699541832, 10725181897]),
   (1851392, [2784221723, 5729572457, 13010920450]),
   (1900544, [16119077250, 16304484807]),
   (1933312, [556837347]),
   (1949696, [5799675208]),
   (1966080, [7740777670]),
   (1982464, [6069322105]),
   (2015232, [7513047207]),
   (2031616, [4486951600, 4852128216]),
   (2064384, [2509402639, 15369327692]),
   (2097152, [16222873243]),
   (2146304, [3501541736, 7973414834, 16067363568]),
   (2162688, [4513231985]),
   (2179072, [14238967091]),
   (2195456, [15089039501, 16601239786]),
   (2211840, [9936650322, 15180519348]),
   (2228224, [8891974442]),
   (2277376, [189952932]),
   (2293760, [2548228582, 5124666256]),
   (2392064, [1449198470, 4910705128]),
   (2408448, [6950052754, 7033016368]),
   (2441216, [7238416176]),
   (2457600, [16437508674]),
   (2490368, [2708818000, 10550960901]),
   (2588672, [10897021210, 14819713847]),
   (2637824, [11085912121]),
   (2654208, [10501580224, 10839319316, 13422199226]),
   (2686976, [1425156064]),
   (2703360, [109372586, 13241476217]),
   (2736128, [4501708983, 8918315087, 11196842830, 16628636054]),
   (2801664, [14692823553]),
   (2834432, [5590132195, 11467257194, 17080297292]),
   (2867200, [6916543754, 14730543233]),
   (2883584, [3190113622, 7034098066, 17122613791]),
   (2899968, [2305094414, 10263635490, 12780360025]),
   (2932736, [5687572385, 10019496344]),
   (2949120, [1251297087, 17124608072]),
   (2981888, [9765524572])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem range8Sparse3_valid :
    range8Sparse3.all (sparseValid 38000001 6000000 range8Tail) = true := by
  decide +kernel

private def range8Extra3 : List Exception := []

private theorem range8Extra3_valid : range8Extra3.all (validException 38000001) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem range8Covered3 :
    Covered 38000001 6000000 3000000 2629 range8Dense range8Sparse3 range8Extra3 := by
  unfold Covered
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def range8Sparse4 : List SparseBlock :=
  [(0, [7174518038, 9241322391, 10672677846]),
   (16384, [1492264539]),
   (32768, [9500442898, 10444117930, 10894872717]),
   (49152, [8288298305]),
   (81920, [3222384796, 3454284605, 10011833753]),
   (98304, [7575048498]),
   (131072, [12956281074, 14703228270]),
   (147456, [13165019304, 14002686342]),
   (163840, [8355059409]),
   (180224, [5285892327, 16644206684]),
   (196608, [8963234329]),
   (212992, [7123165487]),
   (229376, [2809295291]),
   (245760, [3569449401, 5742060850, 10814317916]),
   (278528, [15691051970]),
   (311296, [4562675771]),
   (327680, [16229086871]),
   (360448, [3845366168]),
   (393216, [7508914188, 10012021066]),
   (442368, [10940139724, 12085184772]),
   (458752, [319112538, 4366300569]),
   (491520, [744653358, 10228955656, 10806666597]),
   (507904, [14585717741]),
   (540672, [9282090610]),
   (557056, [11908797511]),
   (573440, [5650044441, 13989405927, 14687528944]),
   (589824, [11664552761]),
   (606208, [15991854355]),
   (655360, [13748224555]),
   (688128, [8932983976]),
   (753664, [4481766606]),
   (770048, [10720891617, 13448209660]),
   (819200, [15294751206]),
   (901120, [3835864134, 13980909796]),
   (933888, [15079716295]),
   (983040, [14774530869]),
   (1048576, [12046201457, 12106162748, 12279136733, 12420699863, 16470026547]),
   (1064960, [6025189542]),
   (1114112, [2139260442, 15892394546]),
   (1130496, [760473591, 13604414646]),
   (1146880, [16026460274]),
   (1196032, [1099003402]),
   (1245184, [8554533726]),
   (1261568, [6266541041]),
   (1310720, [4706400209]),
   (1327104, [7987156612]),
   (1359872, [13369504461]),
   (1376256, [5111955603, 15564109395]),
   (1392640, [2504030354, 6783426684]),
   (1409024, [12286171687]),
   (1425408, [9285526955]),
   (1474560, [16574157374]),
   (1490944, [2159190888, 12923795812]),
   (1523712, [12289470586, 13480550570]),
   (1540096, [9492108089]),
   (1589248, [11423461533, 11697043251]),
   (1622016, [8524016076]),
   (1654784, [4482851011]),
   (1671168, [14265103273]),
   (1687552, [5468607451]),
   (1720320, [8022660376]),
   (1736704, [12458320375]),
   (1753088, [9497040684]),
   (1769472, [17155973983]),
   (1802240, [1541644654, 14222148707]),
   (1818624, [6205633709, 11364655341, 14501046039]),
   (1835008, [2662584392, 6428115589, 13090706185]),
   (1851392, [11806093832, 13279316170]),
   (1867776, [12075489529, 14488397052]),
   (1884160, [2489507885, 2554407106, 7595184211]),
   (1900544, [6002271442, 11903657898]),
   (1933312, [15770805850]),
   (1966080, [14425356052]),
   (1982464, [5631997907]),
   (1998848, [16030947441]),
   (2031616, [850670760, 1344554838, 10548954882]),
   (2048000, [13737673287]),
   (2064384, [11111818103]),
   (2080768, [5194806870, 8126817198]),
   (2113536, [552822656]),
   (2162688, [6753174033]),
   (2195456, [4341276793, 6087329031, 7304540397]),
   (2211840, [2556740909, 4284617421, 15086146968, 16989294894]),
   (2228224, [14342697822]),
   (2244608, [7658800746]),
   (2277376, [1772440102, 12595537785]),
   (2293760, [12785422759]),
   (2375680, [3652232712, 10350671107]),
   (2408448, [9310610715, 13094839562]),
   (2490368, [7171211691, 10280491362, 11355031431]),
   (2523136, [3172114604]),
   (2539520, [9374363714]),
   (2555904, [11871189212, 15434032635]),
   (2588672, [9516905954, 14394947962]),
   (2605056, [15306277484]),
   (2637824, [2821935512, 15417496064, 16718525809]),
   (2654208, [4058136702]),
   (2670592, [2190652287, 9359765701, 9375634279]),
   (2703360, [3245617168]),
   (2719744, [8249513267, 12485425715]),
   (2736128, [1456756820, 16346272911]),
   (2752512, [11912073633]),
   (2768896, [2518827173, 7387395639, 9007613341]),
   (2785280, [15161360904]),
   (2801664, [427123371, 3550574662, 5124561008]),
   (2818048, [3920815067]),
   (2834432, [14681334028]),
   (2850816, [3915620878]),
   (2883584, [7512220994]),
   (2916352, [9337819583]),
   (2932736, [4552118999, 10566865895]),
   (2965504, [1649582455]),
   (2981888, [15280972935])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem range8Sparse4_valid :
    range8Sparse4.all (sparseValid 38000001 9000000 range8Tail) = true := by
  decide +kernel

private def range8Extra4 : List Exception := []

private theorem range8Extra4_valid : range8Extra4.all (validException 38000001) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem range8Covered4 :
    Covered 38000001 9000000 3000000 2629 range8Dense range8Sparse4 range8Extra4 := by
  unfold Covered
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def range8Sparse5 : List SparseBlock :=
  [(0, [2619517221]),
   (98304, [11443251759, 14721307883]),
   (114688, [9508635641, 13018243515, 16554057771]),
   (147456, [4388458652]),
   (163840, [15116447785, 17126733028]),
   (180224, [3771900231, 6614418450]),
   (245760, [6869574347]),
   (262144, [502337860, 2986594881, 6144844586]),
   (278528, [4100142781, 11683493453]),
   (344064, [640840568]),
   (360448, [7082334757]),
   (425984, [289502025, 610587757, 5334173635, 17157195398]),
   (442368, [6766641431, 9146906104]),
   (458752, [663751004]),
   (475136, [16731080818]),
   (491520, [1056057248, 11907719650, 16334939493]),
   (524288, [1755574389, 2092255464]),
   (557056, [1923230261, 14292264573]),
   (573440, [4165202002, 8560636729]),
   (589824, [7064609455, 14548121766]),
   (606208, [14380455030]),
   (622592, [4042511008]),
   (638976, [11232617521]),
   (704512, [16294873202]),
   (737280, [269743087, 12428877863]),
   (753664, [8906781670, 10119808792, 11049124031, 13544527912]),
   (770048, [2278586324, 10541689335]),
   (786432, [15785443550, 16316093098]),
   (802816, [10653668225]),
   (819200, [12271891472]),
   (835584, [7742742794, 14381458152]),
   (868352, [9088246264]),
   (901120, [10879101136]),
   (917504, [890589484]),
   (933888, [8455012539, 10355013080]),
   (950272, [2967754206, 3555991995, 6365106413]),
   (966656, [9067172275]),
   (1048576, [14435837168, 15398369415]),
   (1081344, [2751734714]),
   (1130496, [2389893771]),
   (1146880, [479387655, 4122124787]),
   (1163264, [16991294265]),
   (1196032, [12269741028]),
   (1228800, [9565386326, 10518442552, 11106677073]),
   (1245184, [5660301821, 13880315908]),
   (1261568, [14951928995]),
   (1277952, [13054093871]),
   (1376256, [12008335330]),
   (1392640, [1354023683, 13188216431]),
   (1425408, [4560577684]),
   (1441792, [6046120446, 10832040693, 12301915441]),
   (1458176, [16716767437]),
   (1490944, [10048645019]),
   (1523712, [2043945172]),
   (1540096, [3301013785]),
   (1572864, [8306992310, 8863918404]),
   (1589248, [13238616620, 14757799910]),
   (1605632, [4228047953]),
   (1638400, [3558962806, 14228130223]),
   (1671168, [5359522512, 6466843307, 6730906179, 6824162386]),
   (1703936, [10466142247]),
   (1736704, [16608543035]),
   (1769472, [4327661643, 12306235953, 15513966291]),
   (1785856, [504582236]),
   (1802240, [3908053056]),
   (1851392, [13599305788]),
   (1916928, [10146023810, 13876857206]),
   (1933312, [10114910301]),
   (1949696, [16251089525]),
   (1966080, [9820152996]),
   (1998848, [15449022612, 15823394998]),
   (2031616, [8650819509, 10857097526]),
   (2048000, [1768247758, 12675295314]),
   (2064384, [5030167956, 8763127791]),
   (2080768, [6300894556]),
   (2113536, [12736657]),
   (2146304, [2557788443, 10189408023]),
   (2179072, [6169998665]),
   (2211840, [131167444]),
   (2244608, [12520313330]),
   (2277376, [9284188685]),
   (2293760, [5524119897]),
   (2359296, [14523942451]),
   (2375680, [8469508743]),
   (2408448, [5054425170, 10339232169]),
   (2441216, [14829347454]),
   (2457600, [4736668740]),
   (2473984, [254805475, 13111449402]),
   (2506752, [6319068486, 6610254090]),
   (2523136, [1272111548]),
   (2539520, [3768801837, 4363514351]),
   (2555904, [12000248946]),
   (2572288, [7324576316]),
   (2605056, [13081044755]),
   (2621440, [2863882760, 13254142330]),
   (2637824, [13375776818]),
   (2654208, [15296882546]),
   (2670592, [3810869302]),
   (2719744, [1744057152]),
   (2736128, [1736630521, 2810353290, 12027273645]),
   (2752512, [4733444197]),
   (2768896, [15022146318]),
   (2801664, [4824773596, 12425635637]),
   (2867200, [1146266039, 5558559271, 15730037279, 16346510276]),
   (2883584, [11101620211]),
   (2932736, [14155953858]),
   (2965504, [2495799545, 6377784613, 13483980952]),
   (2981888, [8002828346])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem range8Sparse5_valid :
    range8Sparse5.all (sparseValid 38000001 12000000 range8Tail) = true := by
  decide +kernel

private def range8Extra5 : List Exception := []

private theorem range8Extra5_valid : range8Extra5.all (validException 38000001) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem range8Covered5 :
    Covered 38000001 12000000 3000000 2629 range8Dense range8Sparse5 range8Extra5 := by
  unfold Covered
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def range8Sparse6 : List SparseBlock :=
  [(0, [2720147798]),
   (32768, [15237994074, 15674144498]),
   (49152, [14387864351]),
   (65536, [7812285478]),
   (114688, [2187425294]),
   (147456, [2163462523, 10266769792]),
   (180224, [2222069632, 8440243452]),
   (212992, [3644076184]),
   (229376, [6401845183]),
   (262144, [15412220341]),
   (294912, [15073497200]),
   (376832, [9174145052]),
   (425984, [14116077613]),
   (442368, [654361338, 14736909277, 16196522589]),
   (458752, [13957654971]),
   (475136, [3576977592]),
   (491520, [7394718473]),
   (524288, [1154671156]),
   (573440, [8902505269]),
   (589824, [1109558605]),
   (655360, [6890562579]),
   (704512, [16708322893]),
   (720896, [4517361801]),
   (770048, [11803830015]),
   (802816, [3124934490, 10723844536]),
   (819200, [11746432453, 11869048936]),
   (851968, [12192952834]),
   (868352, [371549669, 2743427114, 6762308332]),
   (901120, [11294389864]),
   (933888, [12566410458, 13116887367]),
   (950272, [4424296840]),
   (966656, [15275844234]),
   (983040, [5999052063]),
   (1015808, [3957600958]),
   (1032192, [6570554270]),
   (1081344, [9845445812, 12251915858]),
   (1097728, [5584861021]),
   (1146880, [3980571601]),
   (1163264, [14889076496]),
   (1179648, [12704641929]),
   (1196032, [10737703226]),
   (1212416, [5964519610, 6414360599, 13055148293]),
   (1228800, [3954348371]),
   (1277952, [342115853, 11103547700]),
   (1294336, [9797915305]),
   (1310720, [12061043037, 16810931658]),
   (1359872, [15608056132]),
   (1376256, [14378386074]),
   (1392640, [5336298732, 15871592897]),
   (1441792, [3235109383, 5789540460]),
   (1474560, [5126676855, 14000776530, 14152681116, 17083562498]),
   (1507328, [2740274967, 15213011394]),
   (1523712, [4047779314, 11446607977]),
   (1540096, [15981536399]),
   (1556480, [15911342734]),
   (1572864, [9146987363, 13492165104]),
   (1687552, [651256884, 1080195261, 4653768790]),
   (1720320, [10823543158]),
   (1736704, [2593412639, 11351024551]),
   (1769472, [16457650523]),
   (1818624, [11924747762, 12107076422]),
   (1835008, [3360997876]),
   (1851392, [9075677723]),
   (1867776, [15495030943]),
   (1916928, [7162126589]),
   (1933312, [6962794913]),
   (1949696, [6296729623]),
   (1966080, [14110875935]),
   (1982464, [3024315154, 9709110291]),
   (2015232, [1877201213, 4006785180, 12440481906]),
   (2031616, [8186405888]),
   (2048000, [5120287459]),
   (2080768, [7820371685]),
   (2097152, [2442270727, 13479606256]),
   (2113536, [9169827388]),
   (2129920, [9661768654]),
   (2146304, [11751481675, 16119075970]),
   (2162688, [6611444911, 7920066927, 11708424702]),
   (2179072, [2218959209]),
   (2211840, [15847383455]),
   (2228224, [3679590791, 13299111160]),
   (2310144, [1764090757]),
   (2326528, [6425703546]),
   (2342912, [2847046056, 9213999176]),
   (2359296, [9920719012]),
   (2392064, [4694622868]),
   (2424832, [4119990980]),
   (2441216, [9387218826]),
   (2457600, [3503604708, 9905104446, 13037003599]),
   (2473984, [10904507643]),
   (2490368, [3766506378]),
   (2506752, [13705163614]),
   (2523136, [13071823685]),
   (2539520, [5612144449]),
   (2555904, [15846146217]),
   (2572288, [3408238774]),
   (2588672, [7404070327, 10329565256]),
   (2621440, [1149583466]),
   (2637824, [13715470698]),
   (2686976, [9690998757]),
   (2703360, [13554262781]),
   (2719744, [14357178137]),
   (2736128, [4412474122]),
   (2752512, [1682171202, 11260835635]),
   (2768896, [3449950877]),
   (2818048, [12168896983]),
   (2850816, [11842806726, 17030173519]),
   (2867200, [14130647945]),
   (2883584, [5918348749, 11315278992]),
   (2932736, [14152806436, 15178359171]),
   (2949120, [12758241792]),
   (2965504, [3252726269])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem range8Sparse6_valid :
    range8Sparse6.all (sparseValid 38000001 15000000 range8Tail) = true := by
  decide +kernel

private def range8Extra6 : List Exception := []

private theorem range8Extra6_valid : range8Extra6.all (validException 38000001) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem range8Covered6 :
    Covered 38000001 15000000 3000000 2629 range8Dense range8Sparse6 range8Extra6 := by
  unfold Covered
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def range8Sparse7 : List SparseBlock :=
  [(16384, [3079710876, 16764908722]),
   (32768, [16725924256]),
   (49152, [14604755690]),
   (81920, [12841038613]),
   (98304, [9780123763]),
   (114688, [3282354261, 8970598515, 10960941943]),
   (131072, [14423412968]),
   (147456, [11770546111, 17055262396]),
   (180224, [9365897810]),
   (212992, [16500758577]),
   (229376, [4280317397, 16936917002, 17019486400]),
   (245760, [3720700889, 5120571411]),
   (262144, [1545823638, 15409041488]),
   (294912, [5320542141]),
   (311296, [4298302603]),
   (327680, [17053278315]),
   (393216, [11075440933]),
   (425984, [14605893788]),
   (458752, [1096886189, 7223992575]),
   (475136, [6571598472, 12897661770, 15335597964]),
   (524288, [9075598560, 9886017737]),
   (540672, [4403193168]),
   (557056, [5917115752]),
   (589824, [5271364867]),
   (606208, [16192299126]),
   (622592, [16096868427]),
   (655360, [16439701982]),
   (671744, [14989583091]),
   (688128, [10082193456]),
   (704512, [8176985542]),
   (737280, [6539235426, 10161877704, 10210214975]),
   (753664, [7060313031, 12631242845]),
   (786432, [5988696987, 11624571485, 13006860425, 14982242642]),
   (819200, [3904192616, 5230408873, 7531147421]),
   (835584, [2632021758]),
   (851968, [7915903100]),
   (868352, [4646486624]),
   (901120, [9155338424, 16104378942]),
   (917504, [5860840151]),
   (950272, [12577882352]),
   (966656, [6430090345]),
   (999424, [2431689947, 13562626893]),
   (1015808, [4267710926, 8262870250, 12428948599]),
   (1032192, [10754629953]),
   (1048576, [14122316505]),
   (1081344, [8382493661]),
   (1114112, [6919628800, 13936759360]),
   (1163264, [14473769107]),
   (1179648, [2286260841, 5007128123, 11355305543]),
   (1261568, [3201368815, 4192249918, 14347994728]),
   (1277952, [4305798261, 8234656815]),
   (1294336, [15415261703]),
   (1310720, [6873676104]),
   (1327104, [6768653008]),
   (1359872, [1220796537]),
   (1409024, [11208541071, 11815479625]),
   (1425408, [8272438524]),
   (1441792, [11166435359]),
   (1458176, [5232464469, 15551433243]),
   (1474560, [2093015842]),
   (1490944, [8592397206]),
   (1523712, [10109751900, 12217276003]),
   (1540096, [10643220877]),
   (1572864, [5173928190]),
   (1654784, [8317481314, 13127494155]),
   (1671168, [6446703074, 9384773677]),
   (1703936, [15159484796]),
   (1720320, [871446043]),
   (1753088, [13013973544]),
   (1769472, [3225477337]),
   (1785856, [11555652793]),
   (1818624, [8152916912]),
   (1851392, [3067245671]),
   (1884160, [12990108201]),
   (1933312, [1916893522]),
   (1949696, [13800468972]),
   (1966080, [9858016127]),
   (1982464, [2212712942]),
   (1998848, [6741545447]),
   (2015232, [13604448541]),
   (2080768, [740391333, 5751751271, 8298432821]),
   (2211840, [6960887597]),
   (2277376, [1416877104]),
   (2293760, [2535801526]),
   (2326528, [271677784, 9618725276, 15519269018]),
   (2342912, [4843415699]),
   (2359296, [6989117964]),
   (2375680, [5901391938]),
   (2408448, [788746258, 11144438354, 15444726687]),
   (2424832, [954508446]),
   (2473984, [5103735192]),
   (2506752, [10288817017, 11661289452, 15752852224]),
   (2523136, [3649177890]),
   (2539520, [4709527683]),
   (2555904, [6048347569]),
   (2605056, [5375142382, 11141341564]),
   (2654208, [9828394836]),
   (2670592, [7738492937, 8825181121]),
   (2719744, [3205572716]),
   (2736128, [7984210110]),
   (2752512, [12563374407]),
   (2768896, [13307666779]),
   (2785280, [6643950778]),
   (2801664, [12261283444]),
   (2818048, [3159581556, 6915707715]),
   (2834432, [2894345194, 6238259751, 9148123401]),
   (2883584, [2422427813]),
   (2899968, [10647541653]),
   (2916352, [906027114]),
   (2932736, [12598928139])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem range8Sparse7_valid :
    range8Sparse7.all (sparseValid 38000001 18000000 range8Tail) = true := by
  decide +kernel

private def range8Extra7 : List Exception := []

private theorem range8Extra7_valid : range8Extra7.all (validException 38000001) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem range8Covered7 :
    Covered 38000001 18000000 3000000 2629 range8Dense range8Sparse7 range8Extra7 := by
  unfold Covered
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def range8Sparse8 : List SparseBlock :=
  [(16384, [10646380876]),
   (32768, [5152952342, 11985539406]),
   (49152, [7570969458]),
   (65536, [8642675829]),
   (81920, [4470253744, 14631163212]),
   (114688, [4073776087]),
   (131072, [9154352501, 10374922990, 12504428711]),
   (163840, [1662210924]),
   (196608, [13881471101]),
   (229376, [2784143099, 11010397394, 14498998648]),
   (245760, [5538828325, 7328592116, 10260461151]),
   (278528, [1837295041, 9111085743]),
   (294912, [14869057938]),
   (327680, [2648957630, 8685725512]),
   (344064, [8198906067, 8631996449]),
   (376832, [13739493339]),
   (393216, [6287349849, 14953904212]),
   (409600, [3930437042, 15038017591]),
   (425984, [2605016658, 9880982011]),
   (442368, [1965192885, 10244953141, 13647247611]),
   (458752, [7176819737]),
   (475136, [1331845493]),
   (507904, [3824338240]),
   (540672, [6013880019]),
   (557056, [14260932673]),
   (573440, [15231956221]),
   (589824, [12684666799]),
   (622592, [2908840526, 15570347404]),
   (655360, [934338760, 8472682929, 14572335676]),
   (671744, [13419980734]),
   (704512, [10548949689]),
   (720896, [2092254824]),
   (737280, [342013054]),
   (770048, [2474714353]),
   (802816, [8381413727]),
   (851968, [12913272979]),
   (868352, [5978038671, 12734293338]),
   (884736, [6734176286]),
   (901120, [1775412308]),
   (950272, [1976731172, 12883060125]),
   (966656, [16128336044]),
   (999424, [725750762]),
   (1015808, [3718439221]),
   (1032192, [1807966770]),
   (1048576, [14676120089]),
   (1064960, [16247873707]),
   (1081344, [11379189993]),
   (1097728, [4965323451, 7827986172]),
   (1114112, [2054506507, 15989956764]),
   (1163264, [5493625096]),
   (1179648, [6847514150, 13862523282]),
   (1196032, [7886416223, 8089104470, 12625105233]),
   (1212416, [5900413144]),
   (1228800, [3865227590, 7713432617]),
   (1245184, [8199063016, 11992737671]),
   (1277952, [12681484734]),
   (1294336, [5722122191]),
   (1310720, [1554076845]),
   (1376256, [14593190000]),
   (1392640, [16078959886]),
   (1409024, [11334279884, 16178655927]),
   (1425408, [332495143, 10562654876]),
   (1441792, [9300109527, 16679794584]),
   (1458176, [8084742398]),
   (1507328, [16119894487]),
   (1523712, [1031967569, 1836364240, 17165472886]),
   (1556480, [7943086976, 10205938372]),
   (1589248, [152388495]),
   (1622016, [8473818860, 11899336361]),
   (1654784, [2620762307, 15354386256]),
   (1671168, [1376952879]),
   (1703936, [1076097061, 11012176142]),
   (1720320, [14953955596]),
   (1736704, [5219973109, 15995126381]),
   (1753088, [15675352207]),
   (1802240, [3057820457]),
   (1884160, [2146710016]),
   (1900544, [8330244458]),
   (1916928, [153187973, 8697172430]),
   (1949696, [8416993827]),
   (1966080, [5136097366]),
   (1982464, [10992554051]),
   (1998848, [3633669855, 5108880298]),
   (2015232, [15759303127]),
   (2048000, [642913543, 12188648913]),
   (2113536, [2062897952]),
   (2129920, [7389315659, 10781734086]),
   (2146304, [17006081702]),
   (2162688, [11830236437]),
   (2179072, [5172721412]),
   (2195456, [11928876705, 15943807588]),
   (2244608, [2875412998]),
   (2260992, [3805537959]),
   (2277376, [6192211599, 12364993421, 15881782310]),
   (2342912, [824521654, 3526457539]),
   (2375680, [4978790433]),
   (2408448, [12879702259]),
   (2424832, [5934280819]),
   (2457600, [3317791161]),
   (2506752, [6759342558, 14193662385]),
   (2523136, [8477848247]),
   (2539520, [2041779763, 3710222870, 16497538839]),
   (2555904, [3994280988]),
   (2572288, [1624340084, 4127196481]),
   (2588672, [200284208, 6192980086, 6628349551, 14181163129, 15676232037]),
   (2621440, [13302383390]),
   (2686976, [6288483764, 9821237485]),
   (2703360, [2770612421, 11861579865]),
   (2719744, [3316808024, 6928286427, 7777466511]),
   (2752512, [8451683586, 13601392712]),
   (2768896, [1868628206]),
   (2801664, [4107526727]),
   (2818048, [3081065557, 5496731861]),
   (2834432, [8802063189, 9083814699]),
   (2850816, [5268234401, 14164382290]),
   (2867200, [573868016, 7112532923, 15597709512]),
   (2883584, [6922742086, 9198454889]),
   (2899968, [15763349615]),
   (2916352, [6615531948]),
   (2932736, [11515552781]),
   (2965504, [9191817917, 10075832820])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem range8Sparse8_valid :
    range8Sparse8.all (sparseValid 38000001 21000000 range8Tail) = true := by
  decide +kernel

private def range8Extra8 : List Exception := []

private theorem range8Extra8_valid : range8Extra8.all (validException 38000001) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem range8Covered8 :
    Covered 38000001 21000000 3000000 2629 range8Dense range8Sparse8 range8Extra8 := by
  unfold Covered
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def range8Sparse9 : List SparseBlock :=
  [(65536, [4433474441, 12389102675]),
   (81920, [12775146603]),
   (114688, [4807968764, 12871381448]),
   (147456, [10795268003]),
   (163840, [4902332104]),
   (196608, [4131432489]),
   (212992, [4779599142]),
   (229376, [6272922349]),
   (245760, [2059491290, 2767332832]),
   (278528, [2949703271, 6766806935]),
   (311296, [1070846964]),
   (327680, [4552213783, 12046190593]),
   (344064, [8127701003, 13636026681]),
   (360448, [10637005562]),
   (409600, [10552120768]),
   (507904, [451032989]),
   (540672, [12503568818]),
   (573440, [5181191308]),
   (622592, [16154511646]),
   (638976, [2191811269, 3240249861]),
   (671744, [4758438165, 7289836426, 13345425451]),
   (688128, [7753454550]),
   (704512, [13569664455]),
   (737280, [1993688071, 6570598773]),
   (753664, [14191739245]),
   (786432, [3272664623, 14150535312]),
   (802816, [3109353636, 13202622688]),
   (933888, [5205415410]),
   (950272, [14433837223]),
   (966656, [10796299137])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem range8Sparse9_valid :
    range8Sparse9.all (sparseValid 38000001 24000000 range8Tail) = true := by
  decide +kernel

private def range8Extra9 : List Exception := []

private theorem range8Extra9_valid : range8Extra9.all (validException 38000001) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem range8Covered9 :
    Covered 38000001 24000000 1000000 2629 range8Dense range8Sparse9 range8Extra9 := by
  unfold Covered
  decide +kernel

private theorem range8Represents (n : ℕ) (hlo : 38000001 ≤ n) (hhi : n ≤ 63000000) : Represents n := by
  by_cases h1 : n < 41000001
  · exact block_sound range8Dense_valid range8Tail_valid
      range8Sparse1_valid range8Extra1_valid range8Covered1 n (by omega) (by omega) hhi
  by_cases h2 : n < 44000001
  · exact block_sound range8Dense_valid range8Tail_valid
      range8Sparse2_valid range8Extra2_valid range8Covered2 n (by omega) (by omega) hhi
  by_cases h3 : n < 47000001
  · exact block_sound range8Dense_valid range8Tail_valid
      range8Sparse3_valid range8Extra3_valid range8Covered3 n (by omega) (by omega) hhi
  by_cases h4 : n < 50000001
  · exact block_sound range8Dense_valid range8Tail_valid
      range8Sparse4_valid range8Extra4_valid range8Covered4 n (by omega) (by omega) hhi
  by_cases h5 : n < 53000001
  · exact block_sound range8Dense_valid range8Tail_valid
      range8Sparse5_valid range8Extra5_valid range8Covered5 n (by omega) (by omega) hhi
  by_cases h6 : n < 56000001
  · exact block_sound range8Dense_valid range8Tail_valid
      range8Sparse6_valid range8Extra6_valid range8Covered6 n (by omega) (by omega) hhi
  by_cases h7 : n < 59000001
  · exact block_sound range8Dense_valid range8Tail_valid
      range8Sparse7_valid range8Extra7_valid range8Covered7 n (by omega) (by omega) hhi
  by_cases h8 : n < 62000001
  · exact block_sound range8Dense_valid range8Tail_valid
      range8Sparse8_valid range8Extra8_valid range8Covered8 n (by omega) (by omega) hhi
  exact block_sound range8Dense_valid range8Tail_valid
      range8Sparse9_valid range8Extra9_valid range8Covered9 n (by omega) (by omega) hhi

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def range9Dense1 : List Base :=
  [⟨[(7, 1), (2, 10)], .all,
     some 0xc8822640a132e5c8132058a1126449970a1cb9128588170c5cb122c5c9132e1cb962a501122c44b912e5c9072640a1720489962c18a132458b96265cb172648996241c11626483922e58b962c489122848b972c40a062a4c9972e509172e5c8962e48b122650b172454893265cb162c18b172e58186265c9972e489172258b972e4cb932c5c1162e54a862054b9326589132e4cb122a589162a54b16225cb122c44b16264cb112c4c2122e089912058b932e5c8922c0ca962c58b972218a952e50390265cb9724548042c58a15260c9132c50b132c48b172e58b102258b142e58b17285c99424403940e549962c58b122458216264cb902e48b952608a960440b152c0cb150658b160448a962c5cb962e5ca152e4cb960a40b162c58a922c54a112a40b97085cb172044903265cb96245c9162e5cb912c58b12205cb822048b03245c9952c188922a083162c508932e549902c4cb172848b162c5cb922c4c81424509162e50b8320089132e48914284c2960458a972c5ca1724589912c489870e58b93285019624589952454b160e1cb062448b052e509132c4c8142c44b16245c8172c581162c48b93264cb962c50b942a4c8162a5c910245c9872c4c997204c8822640a132e5c8132058a1126549970a5cb9128588170c58b122c5c9132e5cb962a509922c44b932e5cb070640a1724489962c58a132458b962a5c9172648996241c11226583922e58b962c489122848b972c40a062a4c9972e589172e548962e48b122650b172454893265cb162c18b172e58186265c9972e489172258b872e4cb932c5c1162e54a862054b9326589132e4c9122a589962a5cb16225cb122844b16264cb112e4c2122e089912058b932e589922c0ca962e58b962258a952e50390265cb9724549142c58a15260c9132c50b132c48b172e58b102258b142e58b17085c9942c403940e54b962c58b1224582162648b902e48b950608a960440b152c0cb140658b160448a962c5cb922e5cb152e4cb160a40b122c58a922c54a112a40b97285cb152044913265cb97245c9162a5cb912c58b122058b922448302245c9952c188922a08b162c408932654994244cb172848b162c5cb922c4c81424509162e50b8320089132e48914285c2960458a972c5ca1724589912c489850c58a13285019624589952454b160c5cb062448b052e509112c4c8142c44b12245c8172c581162e48b93264c9962858b942a4c8962a5c110245c9870c4c997204⟩,
   ⟨[(11, 2), (2, 6)], .all,
     some 0xf30768b397aea110b88465c920b909ede52280c98169414a3604059e688816e06354acd2909744080a00021f1a2010015048002a2729c4b2dc0ee29b7886508c520edc14685820c03b67048819021f0b7b40c292c0263466859595586d215c9ac85e10463321764092f56530dcb0b46101a7fa3854818854148d527d046599e61d43f19820ea468ca29757c556632a18c4c4141009082e422d8523884f8046410324610bca286084ae8a3c09323d48809e0468f31002a310b180398102820968e60b909b2063415aa6230596ac1a32d04147a4d051ad2451e788025160213023dfec20282aacc5f9b81fa09749a410c0520e5802304c30ce53ef16a8be320d0ad110400a4806062e8b95915805410c72450b00227701768ab6d2453c1ca0b415c9ba7828f8808814150c53212c60d3f68141f57804ea0604ea365c89de75125ec4e4541019242f42e39122e94e85ca410425614bcaa85054a28b39a43eca59806e086cda2081734521823a800b820940420998132c260392912305838f1a711320c32080452d2459f5bd08d1f10730a39faea01088a445c9b03b01afa5a610c18349584a120c15de70ab16a0e734acda909240080a00020f1a2401485049006a270bc4327c0cf29b7c0240ac502ecc15e9d83000b9c08c9819021f237b60c2d2c023346285d995106d305c9ac8541046c321644092f56520fe9034e10227ca794405e84f9489507d840519a43fc2f18860ea6ecca28753c556a33a180dc6091009082e430d85239899824401073271036aa060840faa3459913d48809f0668b3108aa310b1006dc902a1096de70a9099a16b414a36210596a80806f04347a4d2509724016600025558211003df4c202a2bacc4b1f81ea21778a450cc520e5c06284c30c073e71688bc321f0ad300420ac826242e839591582d011cd2cc1f00463721764886d365341cb0b415c1b6fa38d4818854150d52392c649bf60941f55804ea460cc23744855663321cc4c41410192c2f42e38522e84f8042410024610bca284044aa8b3d8936cf5980ee0468d22080a354318039810b820968e20b909b2c620392b42305868d1a715261c7208045ad2451f5b80ad1712330a39fae200888ac45d9b83b809705a410c0934f580a124c30ce73ef16a0a6308dcad012400a4a04060f1b94115854410862670bc422750df68a3cc2403c58a09c15e9f87828f8c08c9c090613213b60d2d28021b57284698704e9345c998e541046c6e054409a756f40e71124e94687ca710405684fdea9505ca40529a43fc271806c8a6ecc228353c550a33a180b46091003092a132c862390992205018732711320c160800faa3459f5bd08c⟩,
   ⟨[(11, 1), (5, 1), (2, 7)], .all,
     some 0xa8630884952c0b504234a80b18c2b584614844300d0312c2b48c0358d2b1882b12862584615a46a408635a0221242310c681ad6118c434ad6b5ad41080430816b12c6b0054a5046050d6a1884b1a9601ac4b08d61589615a12b5042852d6b1046210c625ad6a58c201ad2a1880058d435ac481014b5082b48d2b50d430896218d2350d420ac631a5421ac2b5046912463188690a8431ad6118c635286200d4b1a0620884918c4a02c635a0415882318c214846310d4310c6948d435ad2b0a82b0a963584615a4635a8635a00042c2150c6a1ac6b18c4b48d6b58c4108c431a12302c4318c6a100635096208c4b1ad6818c490a5621a9635a1631056118d495a86a02d231ac6208d6810c6a18502584035ac0a10103180635ad2b58c63489225892940d0a525621a5601ac6a48d2a524431a161188411ad631ac6b5294b50969184620854b18c4a0ac4358040588631ac6318c6310c6b02c6918d6b5a46b1a46b0a92340c6148d431a8614a80942c2b504231a86b18c2b585695844300d0312c034ac0358d691886b1086218c211ac6a4086b1a0221246310d6a0ad6118d434a86b4a9411804308d6a10c6a005425042050d4a1884b0a9625ad4358d61589635a92b5052852d6b18560124625ad6a58c020ad21188405ad635ac480294b5082948d281054308d4008d6310d4248c631ac6218c6910869024631896b1a86318d611846352c6200d431a8630884918c0b124634a8431882350c21484430054312c6948d0358d2b0a82b12962584615a462408635a0225242150c681ad6b18c4b48d4b58c4108c431816b1246310d6a500635096218c4b1a96818c4b0a562189635a12b1052012d6b1a46a02d635ac6258d2012c2a18402585035ac0810141108634ad2b50c234892218d2150d4a5a4611a5601ac6b4852852463189610a8411ad6318c635296a50969180620894918c4a02c435a0405882318c2318c6310c6300c694854b5ac6b0ac2b0a96350c6148c435a8634a80942c2350c231ac6b18c4a5856b5844300d431a5234ac4318d6b1086b1082208c0b1ad6a5886b1a5621a8630216b1ad6118d415a86a029411ac2208d6a10c6a085425842050d4a1884b1a1625ad4b58c61589225892b40d2a5256b185601ac6248d6a58c020a121188415ad635ac6b4294b50829185280854318c480ac4318c42488631ac621886b10c6b02c6318d6b5ac6b1a5611852312c6308d431⟩,
   ⟨[(29, 1), (2, 8)], .all,
     some 0x48b4a5a245822d002638e880300e40024a1a205e11d020801e881684c44030a7a045c13d1228294091694f440ac048244c73c022d31e091780d408bc27a204272c000e19c89169c3448b8e7a244e31c02251868013987048bce7a201e439120e00e891308b408a0c78200663d002d28e891490f048b8c3a045e72d000601e811394b0089ca6a241a6150029118810718b040b483a244e73c1222096011398f440bc43a245273d102539c8817147448bc03a045e429122e10a09170474409ce72245871500250168912847408ac86a205a73d102e09e88059474083083a245e339102f39c89038cf44818c5a000653c122511e891090f4409ca72044e73c102f31e01109cf44884472245c639122300e80128cf0483c87a040e43d122628e89129434409484a245c13d122d09c010398d4089422a005e43d122f38a890514e4088c87a044c13402272988017947048b087a045c435122631689161cf4089885a205802d122930489179cd44098e3a245e13d122f29e091790f4488c46a241e525022731e8803909440bce7a245e415122239e811188604094c12244a538122539e891614b00894660240253c120f392891680904888832245663d022b38e0912907448bc23a244a40c120e00e091790d4009c632045e53d122d29a81159c704818c78244843d100738681131c54480ca38204a61c002721a81150cf448b4e32205201d102619e89121cf44894e78045e41d122520e891194f408b4878244e52d122321e891194f44090e78240a70d100b396091794e440bc27a245e51d122f01c011384a4489c2682444610120729e8812005448bc8220046539122729289008c74089ce70004411d120f38e89169cf0089087a004c508122f08c891794a440b8a582040315122721a891290e448bc83a244e03d122b20c001798f448b4e60044e01c122329481130cf4489c66a245463d122729e89061060483c278240a719022f28c09179ca408bc47a245e32d122729e891710f000bca1a244e50d122d394891390240800a7a241a739122f212801598f00828e2a004e60d022b316880704e04098c7a2452739102a21e09068cb448b421a205253d122530e891298c4489ce3a244a32c102129e8813947440a4e72044653d022f39e09169c9408a465a204861c122c38e801194f448b8a5a241a435102d29e81050464489ca502456235022d204081210f4088ce7a245e73d022a2968111985448a8a5a041e609020419e88111c74481c67a244c135122421e891798f0488c850005c539020139a80179c94⟩,
   ⟨[(113, 1), (2, 6)], .all,
     some 0x3cc5800065815ac474e95114c4243e63c20218c8bd721a71a89a62121d22c1210c605ca13d30f44011090f98d0908ca00c4cb69d580628808748c840461907aa5b4a9d03144043e22424012883002d214e08ae2121f33e021094456b16c38f00511090e99d08006100f18b69c7a22b804868cd8004358160e5b0e8d13144043c46420222c03d52d074e09aa2020f2361211c4456817d38a44d70090b91b09006a02f4cb29c0a04b88481ccf048465913864e4eb813404041c4740003ac02d52b071201ac2021d13412109404689090a700831080f90f0000ea22954969d7a06a88087cca808451107821b4a2d131c4241e66c0423a80bc20f835480aa2121e33e10019245e396c3a940d71010d91b0000eb22f1096106a029884858cf848025017a44d08bd114c0240667c0023a48bd70f875e81862101f21e10114205e295d2ad44c71090319b0108ca22e4c9a1572261884824cf840460917a85f48b401580243e6482423a48b0623a71e80862121e31e00101245e38283af00d70090719f0108cb22b1cbc1d70262084078c4000435905a81b0ead01584243e6682022888bd625a64e80a22120f33a1001d641cb17d3aa4454109059980908c320f583e983022308403c4d8400758172e4f0eb912484243e67820012c8bd52da71e89ae2021f23e10119405ea02d22f44451080f89d09084200f4c3c8d5826b88087c8d8404349152a1e4a8c035c4203a47c24030889c22da65608ae2121e31602019245a996830f00d50090f99b0808430031cb6995a04a884870cc8004759072e5b0e3d13544042247c00012c83552ea55609aa2120f1321201c440a997d1a744d41010a99008082100e50a69d7a02b88482c8d8400610160a4f4e3803404241867404232803852f8550092e2121e22602109405a182c38504c31010f91f09006922f4496157a06888485c068484251078019463d01144201c46404232401d02f864c80080101f3100211d441e195d3a440d71010f11b0008eb22f109e183a22980487c4f808455017a65b463d125c4241e64c2023ac0bd70fa71c818c202072341011c601e28653ae44d70010681f0108aa226441e0d6a26b08083c8f048461116a0464cb8014c4243e67c2423888a8305a25a89ae2101333e00109645ca12032f0043109079970808c9227103e9d7822088486c8e848435907ac534ca5111c4202e62c24218c8bd724a75e89820120733a1001c640cb17d32b4057109039930808cb22e58209c082238848⟩,
   ⟨[(19, 1), (11, 1), (2, 5)], .all,
     some 0x81ca1b344301806075080c0083c41632868b5050ea01190327a864f00d9e01b1c4303a828310d1ea193843638800c50d9ea0b150106884c710d142112d4363286ce10c96a1a0d41652804f504980183d4246a864d00c96a191943472064240c1ca1a1d4147a004750c0aa12354227882c350d8e21a394127a048f5009e2193c0323a860d50882a1a0c4243a848650d0aa1a2d4325a864e40c9ca1b34410308686100062182c41632868b5058ea081d4307a864f00c9e0191c4303284011091ea191042438820740d9ea0b350106a04c31051e2012d43278868e10d9e21b1d0301a828f5049c2093d0362a824d50996a180503448864600c1ca1b3d4145a024f50400810354266882cb50d0a218194306a064d5049aa191d4327a860350c8a81a1042478048750d0aa123903258864f50c9621b2440238868e500162103c43612060f40c8ca081d4307a864300d068093d4307204090081ca1a144303806075080c2093c0123282cb5051ea013903268860f00d9e01b1c0303a828710d9ea092d4362a820c50d9ea0b150144884c710c142133d4367282ce10892a182d40650824e50d982183d4244a864d40496811194247a064350c1e818194047a004750c0aa12354227886c35098e0122941278868f5009e2193c0321a860d50882a1a0c4243a84c650d068082d4325a060c00c9ca1b34410388687108060183c41632868b5050ea08190307a864f00d9c0191c4303a820110d1ea191842638800d50d9ea03350106884c71051e2012d43232868e10d9ea1b1d4361a82cf500980083d0366a864d10d96a181543440864640c1ca1b3d4145a004f50c0a810354266882cb50d0a218194127a048f5049ea191c4327a860d5088a81a044243a848750d0aa1a390325a864f40c96a1b24412308686500062102c43612060f5048ca081d4307a864700c8e8093d4303204090081e81a1043038060740d0e20b3d0026a86c31051ea013903268868f10d9e21b150303a828f505962012d43622824c50d9ea0b050144884c610c1ca13354167282cf10412a18394267082ca50d8a218394346a864d5049e8191d4307a864350c0e81a184047a048750c0aa123d02278844f50c8e21b2140238868f5001e2183c4221a860d4088ea0a1d4303a8647509068082d43252060c⟩,
   ⟨[(3, 1), (2, 11)], .all,
     some 0x209041a69a6da48a49a48a40a0906836906d84924830004ca4806d86c24934926124124884900522884830032d84596934184934536420914934924d308809a41040049101a0d14920d860005b41048968048a6104530d34900da4992134d06524c34ca4c229b0104ca0934d265349209909b2904924d849b0d36994920d84906194936996c34124992d26506820004d845a4d24922124d04d244b08a6da4c904141225844b49000240221240a4d10d80904da24229268a4506836d869a0910814920930936824410134d20936024504d84ca6d14d248909249228a4934880510c80c26da69a6930c261928169349349808b40a48a41349968241a41b6934904924d361841001265b4134d34124924884d349369268369a01b6902926da4ca4904924924524d20926124834d229200148b4936820810d26c248a4d20c241b41249a49a48361a2c249265869a0424d24014d26194db0ca08a6db29a4586c209049208269b09064369a0524920d328249340260249a6d265b48a2c160349b61b4d24436c04010934936c22904914db49a0120120d24d86922934db40349825244a4936d905204b4924d34984da41328205249325809849845a2986c12904924c34c34db4c26c169a28a48209a4906d30d205b2510cb4924024da49245248261a48b01a29109041068229165068048a4da45244249a61b68365269a45241968269b4d229841249249908248308b4d26934922826806914c961348969069101361269a69a4932922da4d16934cb2d069a68240a68049a48b0d06934124920d364249a61b6926c845129a4d021965a0db29b68369340a21a65241124241225829369a4936914834d20c86130d24920886da6c36d04d365209060245008268244060329a2980926d348b4802d849a68304b65369a49209205849168204b4c341009325b6c805b69b48a6db08b45a21b4906d22d268045b6d24130186110836924d22c32c24420d009141965a49245249908a2922910922026936d20124d30924996da64b6514c24924924d36992d169a41a2126d30db4d141848229349a09a44049060⟩,
   ⟨[(79, 1), (11, 1), (2, 3)], .all,
     some 0x4419e404d8801204122a0c3369693130140167551002503260606012c2a2304f24e604029027995420b6030d4985a04f1a08c3468792130340147151863d27142612813cc8a305525646482d026115401a709c44984204e3220037a930a0209409e411086f80f3700100134c283057a1e6e48250239c4061394bc90100000b1288031e139b900a009c251106e12f112216813ce0220d824a4e44050071d4461ba49c18801a04032a0c33483831301401e5551020123260404002402030cb24e604429026991461b6430c818580471a88c1469692030340127451863c27342612813c6aa301525662082d027095420a708454985a04f3a28c370971a130040964110866d273720128134ca83057a446c48250239054613943c94104000d0088037a0319900b409e651184f12e350216811ce2230d481a6e44240270c44613b49c18801a00332a842341193930b408c545102a0250226068038c2030cb2482844050259504619e410c8905004520a0c1669693130240126551002d03240602012c6a2300f04e620028027195420a70a454985a04f3a28c3529792130340947111867d261722128134c8810572566c480d023915461834bcd4104204d3020027a131b1209409e401086f82f370010013442230d6a1e6e4c250229c40413b4bc80000a00b32884314139b800b408c251102e127132616813ce0220d924a4844050279504619a40c98801a04132a0c334921313014016755102050226060401242a030cf24e60442900699502036430d8185804f1a08c2469790010300147051863d27142612813c6aa301525662482d027015421a709444985204e32288378950a13094086411086fd0f3720100134ca83057a546c4825023985061394ac90100000f1288033e1399900a409c651184f12f310216813ce2220d0a1a6e44250271d4461ba49c18801a0033228c33401939303401e545102a0212624048014c2030cb24c6044250258d1461b6430c818580473aa0c1669693130340027541803d27342602012c6a2301725662002c027195420a708454985a04f3a28c3509712130340945111867d271720128110c8820578542c48250239154612a4bcd4104004d10a0037a031b1209409e610184f02f360216013c62210d4a1a6e44240268c44613b49c00800a00332884234139b930b408c155102e1270326168038e2230d9240084405025950⟩,
   ⟨[(61, 1), (2, 7)], .all,
     some 0x80f9250292748a2c0705201033e46051162100a59523ab81e20a0104e91dd44e9a50212548e8826c9001093e47621004940a59d02b900b3420524f91d040c1a002163c88ec03cd2814b3e475401e6800a59523b209f24a040cc9151c0712402925c0acc25cd0800930472703e6840a594031189a34a042cb91c1c0f92100946004cc05cd2804a2607520364940a08e223889b3420100f808000f9a1028654860c23cd0804928427303e6940249c02aa09c3420524a81cd44f1250092788cc20645281493a064713a4140259723a381e348050ca119d80e0a10296500e8026800814b28076612e61008181033381d30a012ca119584a9a400165c0c8a07c9081013a431603a4840a59f012a89b240042ca90d504f9a40296588e88270d0804a3c014710a6800058d03bb88d342042cf919904f1a50292448c86230d0010120475603e0900249602b281f308052cf004cc471850016540cc025c90010b0c445303a28408594020201c20a052ce01c1c059a5021458088e268d081481c460713e6900a59f032909c340052c790504488a500924c886e2444281012e454013e6140841f0393891348052ca8159c0e9200286548c46264d001433c06431346840811703ab8193480004e919940d9a000164408ae27cc2004b3a450413669408583231b01f3480424390d444a0a10216180eca26cd0814b28075603c69408592002209934a052c9800080d12100967c8c2e270d2814b2a005503e6840a18722a288e248012c88115c4f825029654860a22c80814b2004671300940059f018b89c1420524b819504e98502067084aa078c281430c06451322900a49e23ab09f3000524e811d0451a402805c8eae25892810a3a406513868008595018101d14a0428a11ddc4f10502962c08ea07c12810916074013a6140a0172333817348052cf109080c9a502925402a6278d2814b2e453403c6800859d02188810420524f81d044f98402925c86ee074d2810b2e465103c6840259f238a89a2400420b91d940d0a10296348ee426442004b2e454113c6140049423a181e34a010cd01d9c0e1a50202740aa607cd2014b2a463511c6940a496202281f34a050ca01d5c499a00206780a6807cd2814b3e066113c6940a199232909a342042c8919100e9a102867c8e8e070d281433a036613c4940a19f21bb89f142010cb915c44e1840294708ea0074d200422a077402a6840a59521b081f24a0428a019c84f1200216700e82038d200491a077703408002011232801e00a040c7119504f98502127c0ea807892800b2a437513a6940a41c233209634a052c38155c4f9250286588e4a0709081412e06770384900a49c22a089f34a012ce8109⟩,
   ⟨[(83, 1), (11, 1), (2, 3)], .all,
     some 0x30089e8011202b9408825e304bd1903404338112c3c22a2a320080ae60b08960810e4cc88001ce14192b18aca9990a028180c125e0157922014012205828b40093a7604000a3030585881390a00901140125a2e18af88c91202998282616115d83b230053185968b860098504280866092093845204a88c0158c024b07102209d902023982cb408211912a2100173018209062bf2444680a270b2d038c4574e8890158a160a0d1889e9101a00b9c00901c311b43b22404720192c3c62bf2320000ac40a09160c14e44488010c614192b18a8a9890a02b180c8252314290801001338490cac2232a7600808a20305858003848809001c8124a2b18af89d912008882c160e1155832224051085960bc0099a1444808e10820838c1290a80d014cc125b0f102b81d902021982ca01a315913b2300573050689862ac2544600a66092d92085744a08400580160b0d18a149101802a8c24b414311a43a22405620192c1c623f2300680ac50a01178455f0cc890148a161b031888e8811a02b9808825e30439190340533819043c22a2a720080ae60b09948811a4cc81001ce16092b18afa9d91a028182c165e0115922024013285128b40091a7644800a3022585081390a00901148125b2f18af88c90202990282416315d83b230052105968b860880544280a66092592845644288c0058402430608230951180229c2cb418211b53a2200172018201862bf21406802830b2d078c4570ec890158a160b0f1089e8111a02b9408925e311bc3b02404738112c3422be8320000ac60a08160810e4c488011ce14112a18aca9990a02b18049252115792801401330482cbc009227604808a30305858803902809001c0124a2718af88d112008882c061e115d833224051185960b86009a1044808e3082093845294a80d015cc125b0f102289d902023982cb408211913b2300173018289862bf2444600a270b2d928c5574e8810058a160a0d188169101800a0c209414311b43b22405520092c3c62bf2320680ac40a09170c55e04c89010c6141b2318a8e0810a02b9808824a31429190300133819042c2232a760080aa20305948803a48881001cc12082b10af89d812028982c161e1155832024053085928bc0091a5444808e30025838c1390a80d011cc125b0f18af81c902021102c2012314993b230057105168a862882544280a66092d92845644a08c0058406030d18214950180229c24b418311b53a22401620182818623f23006802870b05078c55f0ec890150a161b⟩,
   ⟨[(41, 1), (11, 1), (2, 4)], .all,
     some 0x64121b42b432498ca9500804c7d4a50c8261ea42464811b509e320884a95b1804c3d4a30c8222c852064010d00b830498fa95d192444c48f8c02438804864131652bc10008fa04f180406548f009001a2540200014520820098ba14e0800c1d0ad8c1061e857864001f122232018f891a010446d48d8c0223c856c60910750a6300085a14a1900c794ad8880034214c40931f001410488a281e19208790828c00434a55c24931a029432400da8111024c7d4a1048261ea51420821f528e32488ea9420800c3d4ac0892606247864010940b032098fa95d19044744af0c8203c806464130350be30088fa15b180447840f0c8002aa14064011d423800498ba05d092405c0af8c1041e847864121e52b022018f891e08044254898c1221ea52c609017122e200183214a0900c1d0ac8c90210054c44110f101610498b89161924468086880043c215c00931850b410008da81b102087d489088042ea51c00931e428c02480ea8580000c7d4ac8c92606a47864021b42a432498c895818044344250c8263ea42464811b50b632088ea15b1804c7d4af0c82028a12044010d40b810488f295d192444808f8c0043e844864131652bc12018780151804445481081221a2560208014522e20098ba14e0900c150ad8c1021a857844110f122232018d891e010446d08e840223c856c40110750b630008ca90b1920c7948d8880036215c00931d401410488e285e192087d4a08c80436a43864921a02b432498da8111004c7d4a1048261ea43464821f529e32488a895a1804c3d4ac0c92626a56024010d409832098fa95d19244544af8c02438806844130150bc10008fa14f100406440f089003aa54060011c522800490aa04c090045d0ad8c1061e847864121e122222018f891a090442d48d8c0221ca56c60911750ae300181a14a1900c5d0ac8880034054c40910f101610498b89161920c790828c0043ca55c20931a12b412408d2813102087d4a1008260aa510008217528e12488ea85a0800c7c4ac0092606a47864001940b032098d895819044744a70c8263c846464110b50be22088fa15b1804c7d4af0c82028a12044010d403800488ba85d192404802f8c1041e847864121652b032010f801d18044654890c1221a246c608016122e20018b814a0900c1d0ac8c10212057c44110f103632098389161124448086800243c856c40930b50b610008da90b1120c754090880026a51c00931e421c00488e285a092087d4ac8c92606a478⟩,
   ⟨[(43, 1), (11, 1), (2, 4)], .all,
     some 0x1448000c948e830231928d907040b653bc2600548a7044800ad844f8b8015008d517046a6422e0e0802406705c11a0844a88803412156160422240a22e00144054c1001a404c70a0220021dc0004284433e2c08d64a43c54112094e90280251091f050469012302c00d64877c4c102910cb8102258289b160003212b20000468a57c5c108900678b8214b298f170042043ae2808c6c277c5c110094aa0a0204309960604622538e2e08000065c50102c94a60b0205129c80100496531c2408d40a21c48018d94e7838215128d707046a6430c2608144a6745810ac940e888230828df17042a652b6260004c25085001a4004d888010021d412042a4413e2e08d64a63c14118094e90a00243091606042b052322e0094482685c012914cb830225801db040009213b42c00c6c857c5c10a990c5838035a200f13044b0529e080842ca7745c1028842b8a0224b290a1600622418a2e08448277c5810a494e60a0204121ca060048613be2c08d60a67c44110490af0102053289607046a6530c2408144a64448002c948e838231828dd17042b653be0600148270c4800a9844d8b8014020c517046a0432e2a08064063054118084ca88801430156120422250922e0094404445001ac04cf0a0221001dc0000096433e2c00d44a07c44012994e90380351080f05046b012302408d24877c5c1029140b890225a281b160003213ba0408468a53c5810ad00678a0214b298e16004a401ae2c08d6ca67c04110090af0a0205309960604622538e2a08100a65458000c9486030211929d90300036531c2408548a30c4800ad8466838015128d517046a6422e0e0814486745810a8844a888234128d614042a250a62e00144254c5001a404cd888010021d412042a4413e2c08d64a43c5411a094e90a00253091e070429052322e00d44876c4c002910cb830225828db04000b213b20000c28a57c5c108900658b8015b280d1304420538e080846ca3785c102884a38a0204b291a1600622518e2e08040275c10102494e60b0205121ca040048653be2408d40a65c44010c90ef018211128d707046a653082608144a64448102c940e818230828df17042b612b6060004c27084800a5044d8b8014020c416046a4432e2e08d64263454118094e98880043091606042a050322e0094404445c01ac14cf030225801cf0000092433c2c00c4c817c4c00a990e98380359200f01044b0521e080852ca77c5c1029042b890220b281b160002251aa2e08468a57c5810ac00678a0214329c216004a613ae2c08d60a67c04110090ad0b0205329960704602530e2a08144a6⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem range9Dense1_valid : range9Dense1.all (validBase 63000001 100000000 3385) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def range9Dense2 : List Base :=
  [⟨[(89, 1), (11, 1), (2, 3)], .all,
     some 0x240d1491c0d88100424801098593c4b08e40a8ad61408dc304261856001446a0a04280e4d00c3a90026b01402470b175921d481525842803a859b6c00ae002821604084c2c9c270650054d432200cc12099240980282158500730d05c0c19c8151508881188701a4d0ce40898d25409d804110787320101092804c41e2c33c1b80084951502160d2049e1cc81110a4a811b038908f0e8400104454099c18d944035205482900048e1464b1c1b902a02195002007368180c0814102c881118412c8d0cc40a8ad65008dc344745856004444a0800220c4e01c3b90222b49402610b1419e09c81504a8a8139059b4cb0aa0028ad01408542c9c2185400508690a04ec160d8282900086958002370a07d84154011350c880328300a4d0ee40808d65401c8041007063205450b2204041c0d92c018020691850256050548a1dc80511aca811b078904f0e040098c45409181c59478372054d292800ca1e6cb381b900a0059100040f2249c08081410a888113840948f04c40a981250009c3ccf440550040041000466084a81433102a2349400240d1491e0dc801042ca0109819b84b08e4008ad614085c34c061852005446a0a04e81e0d00c38900a6940402470a1758215481535842803a859b6c40e600a88164408c8289c270652054d4b2204481c099240980282118502730d05c0e1dc8151508a81198701a4d0ec40898d05409180c514783720105292804cc1a6c33c1a90084951502160f224961c481010a4a8113038908e06c402984440019c18cb40011204486100044e0c66a1c33902a0259500240f3691c0d8814102c881018512c0b0cc40a02d61008dc344665856000446a0a042a0c4f01c3b90022b094024103161960dc815258c2803a859b6ca0aa002825204081c2c9c218440054d632a00cc120d92c0980286058400370c07d8c194011350c881128700a4d0ce40808d65401d0041103073205010b2004041e0c92c018020495050256050049a1cc01511aca811b03890cf0e8400104454091c1cd9448352054d290804ce1e6cb3c1b900a0019500200f220980c0814108c88111840248d04440a88d2500094344f45056004444a0000620c4e81433102a2b4940025091499e09c8010428a0129019bccb08e0028ad41408543c8c61852005406b0a04ec160d0082990084950002770a17d8415401535840803287936cd06640a88d65400c80018270632054d4b2204441c0d9240180286918502770d05c8a1d88051588a011907812450ec40098845409180c514783720505292800cc1e6cb381a900a0951100040f2249418481010a808113808948f04c40a980050009c3c8f4405100448410004460802a1433902a0359500⟩,
   ⟨[(17, 1), (13, 1), (2, 5)], .all,
     some 0x27413200984240400a1015020815218a00c048430419905c802434013a091824c21202004084881240a90c500202021820cc82c40161a009d04c8106108018028c05408205406280301210c9066413200b0d004a8246083084808014212a04902a431401809086003320a9005868027413304984040600a3095020815218a00c040032418905c002c34013a099020c20203005184a81240a80c500602021920c480e40121a008d044c106109010028c25409205486280101210c9066405200b0d004e826609308080c014612a049028031401809086483120a9005868007411304184240600a3095020815218a00c048432008901c802c34000a099024c21003005180a81040a90c500602421920cc82a40161a009d048c126109010028c25409205486280101200c9066417200b0d004e824609308480c014412a04902a431400809086483300b9004868027413304184240600a209502481521880040484124199054802c34013a099824c21003005180a81040a80c500202420920cc82a40161a009d0488126108018008825408005486280101210c8062417200b0d004e8226083084808004612a04002a031401809086483320b9005868021413304984200600a3095020815218a004040430419905c802c34013a099800c21203001104a81000a904500602401820cc82e40141a009d04cc026109018028c24409205486280301010c9022417200a0d004e826609308400c014612a04102a431401809082483320b900586802541330098404060023015024015018a004048432419905c802c34012a091824c20203005184a81240a90c500602401900cc82e40161a009d04cc126109018028c25409205486280301200c106641720090d004a826600308400c014612a041028431400809084483320b900486802741330498424060023095024014018a00c0480324199054802c34013a099824821203005184a81240a80c500202401900c482e40121a0095044c126101018028c25408205086280101210c8066417200b0d0046826601308480c014602a04102a03140180800648312099005868027412304984200600a3095020815018a00c040432019904c802434011a099824c21203005184a81040a904500602421900cc82e40161a009504cc106109018028c25408205406280301010c9066417200b0d004e826409308480c014602a04902a431400808006401320b9005868⟩,
   ⟨[(31, 1), (2, 8)], .bits 0xa1b40707274c084e4a8894909d38102171627200f68444a185c948889ad29185b40327272f0e4e4a12181c3d9db929537a7072e674e464cc65418a50cb5397b7b5272f6e2d465ed8401cbd9dbd30797b7840e274f0c1a5e5c9cbc2d3905297b1a525276d091e5e1cdeacad9dad392a797230f6e23481e4e5c1cad85151d5b4b68f256f08044c0ec4ba3d353d51727a20fa80e611f565ede8e38bdb975797b78e288f675d5914de7eb8b190356d5b32f2c8d4d21094e92febe1da97d397e5baa1aaed7f1f51dcac243b9570651c393aaa6877e5b551ece1eaabd7d7d517bdafafafbf47155b66acbeafa56c5d6b5aeacac77541d4cfef6aebc7dac7d75dff8a05ffd75d070df8be38a37d3c67fa9a5a7af4f465736be8a3c5f34246577e2badb5f89d532c0fb4befbdbfd7dff6f78fbf2f654623b7ce0eff9bfc7df3ef7edbbbbd44147e7fa9ee0edf7286fb75c7bfbe71d57d78579c3ebfdd1cb1ecfebdfb77fc4ff37fdb37e3eff9fb9bf4aef1a6bcfc6f5fbffd8ebfff9cbd3ffdaff23fd1dedc7df7ffef9ddb066b7ddddd8bdfdf59fe7ae9ead606f5ef69de2d1f7cebbda7faff97a5c6dc1,
     some 0xc2200913804011860241012715800294000088ac040918708812603148204882300009c03091868800074e0180085e0900843842010a6806105421500049628040c0002081118ac0056904c246ce0a00188445090170a41232801024c1a09001104400010608802627010000cc0200851452010820a4022641040484a0380002c56081848841216611420c980a00188c02011838240232d004002dc000091ac45001a40a40216a0002400a0b80012c120121082c027610140069c0100049806090a20800034d14800854230005ac06083048240272b1500449808808ca8140128202c10464050242ca09048c9813003060880204700c20210090488bc43081260840002b00c006da21048d0851011b3020021670102425421809830160031482e0030411c00c00220401b012002930881202214c24ad8080004a446012a60a21030e04004e8c2180052c020812500c0240514020e9c29008d2c13003a50820014d0000000c2800093c170812080a00067058004842804052014002a60200040f14004244210081305200024024020420082441a0100082851080a508a1010215c20ccc09848d2846080a788400241108240d62804809c11003210021200c1440065009048c8c11011140860014b0502008228040dac12081218a60202501020a900384112414080a48201054601c204522b00840c16080048081246a1482000e000409ac16001010ae0004614c2461a2b0001a816010b28a0004251480064e0184942454010158240234600004e1e08800d0812081830080224505c0484e09040830430829682a1024501c004ce010415b852090a50a41212000c0445c2b84802040083170a8122220040465408048c0c52090b508c1200b0080069c230488b412012a288c1272f140002c2030005a0160113100e002280402008223000438030039000c103200580021203840928160022788602205110008880a808dac16080208040226e008004860b840d38500000700a026420440464c020009a446093a708c0224f00800ec80004048813003978a40266d04420c542184902857000b08061236b018042182184993410011270261220b0000061228040d8c10001110ac1246c05c0005c0100143c050920508610248008000182280801412011800a2004441080020229848c3005091a382a00002140002dc0180981844011258a61206b110046960b0095a41000113008007430402465c08040c1047000178aa10408050046822a00151040090858841010d10c04c8621040d90400912202a0014404c246402a0001b4410101682c0000a00c206540900108850010300ae0010f14c248540200119c05083178841010700c20c8a0880891403090b30261020e0002009⟩,
   ⟨[(59, 1), (2, 7)], .all,
     some 0xa0018141b90224160030244700268a5884010c002a00500041611c15180822082669029140644106860057480188204082426c0010001400800102b2000086300ba442002060c205260288840c8c44a6900100c0708c90c00142103e50821a052001008e1012408c882018824ae915810c0619890802b2010306a8030414c4203812051488c880051884268158100031c800500b42001213928204284205471002080c8820d94e02080100041718c0550206010286190ab0020030208200140098000900442600010081214881900200080822021b01444201ca4013000d806080e202000490081a04484d221620034200002006c4206c4400408088020c84c022d0081000a0941480020010102280924108030244301648280060b86c02c11181000a3d4148a0102083c01808200640001494214000c0060110000a015800c1f10084180220180c731002404442078c204600200020f12042450110081f30081120802102410100344280104c412014005086098c408480410040c0040590086000046200810148420301205540a5080029204ac804b1040f288009a0b020818789082454441000212404884082040264081058108180181048086008340900120500430684201008218800708402011521041631c14020a40000a610098004400018a02104020882029a64849151000111c880520922102811902a00444001c870000084880079c00889043000033cc85ca0a6010063890110108400786320708a9882071ee008c0011000020c0512090200301810a24128000141120148088840a1cc0008052100032cc04020220001e319088014441064a7206002c8040e062080d0121081439c95820202003c41803a412441048c025420a98040e0c4484411b1081039490900922000621821044080007c4221248ac8040a9e8004914b0041d2840412234210265190b0406c4001023244682c0000b80a40cd0430000d28001000122183a508299450440070b3053000d0040f10640c000b10c0d30081c22360081e501028052000070f3201202c00008106406005810c1d000811008620032511220016c4100821042480d0000b80a424005a1001a3d011c22a2000022180b1044c410642621228250800484608a01490041c09404d80142082a0b82b2002000010e001620a000006106028100b0081b208800a2120182a38003040640002ca72024800084010c200210410080804095400b00103e120232016c4205c750172020080079c20a0c1121000738404802922003e709288402000074d12464080084049c408ec0181001118c01982⟩,
   ⟨[(23, 1), (11, 1), (2, 5)], .bits 0x80c267c980c807e10001868104170a80361042e8929c91002000e10504c764048083a64502500e28a054dc08a00a40810001028184091220940a08a8001320891605e04c0010a9c02487a9cd00c0a8cd04332e0c003021280490e900b27a714c80cc0321009310a0041548003430e484a004e0a402c4c8a002c70cc584808a0184087b080058690020ea638921cb206414ad0420140a0901323346009421e1e8b182b2e12728a88884121c0d9111f748a0e0100591a8fd8923db50e981e6818494ad97a0155c68a922ac6684198090a02da3a9c1a8014a8115a83205861021048138594101a214edb0288b649e00cb890510470c18037044a1df9a0d0ef588042dac558907d28ae89352492cca3de18470fac940b0dc29415d5810e0bca89049550d66089b18b2a44b9ad025682c45a81012646d080b3129e77ce1a9c54c10006a09220c2d8b28a492518f89fa0a6f69c7aa402746f058ed5fcc2d259a76f1034b0823238cabe384d80262c11da62b66874db9a35e1c468cc85ce98e13d63ccee9f1d3cae0b47e79311bec598709227dd094915a9d438e7cb30979a771a46a11bbe0542579a25d,
     some 0x20440940680081c061008400041980181328002200400c8140080200120184000c28000c00000c1200052000800c209090406b0200442506804a0150000021000402406a80810111008220024400008080104184202020742040408400a10000e80000406008840800010000a000400600800020001140000204146500880800010008a028290440f0c80041000300020204400300000a00040a20000422001800808099002000010021050c021c080012030800600022800010090122200242010108880801002201200402506808009089024000005000092008081804049100040000600880300103c31200c0450e00421101040a322804020070c0a011004081008304200088800a489020000074605080840084010068000004000600400000800211202c224000c420c0904022200402440080c8020180288000192000e0848040990000000006000300800c000420002041244008c08000000088020040210220081a0010040100112400184080050900000082024103a0000810800081000000000acc019408004a100202010c0c00000000129120004210000820608141a83000c0240a80000419801e2200246040000400800900c1028180240ca8400148940411000140008044019010406b008080200400401058001002200002407a8ca08010008a008142200204c0000180008000242000624401441100c1000416240804080a518012900018240088800001800003200004200000800b01800c200028464038000040080381020004000204800e08040a000804001032048090910108200204210008000540100201001820400a00000080002a20014204000840010000120128040040620081358801821200820404a8000c40000011200000402044a0708042e3108084040a00000500000610080102005000212511000020804640028880180084200200514000008c81b40000e8100044000c04000018800280000526002244200010000120004401028c00030180049008082400a8408010880200320410440320880a48040a200815040098c0000400000822010044042c821948000002200120001080001580018330030000008880091110128000500240008000f58000810000100400000804080014822001025002008021804263000040210c804804000414a028042000404420210042a010005024020080165804000300352400c24c20240040411000c6000220021501800a82202c2040780000c18800002003006000a00800000020902045641008000074800301020412000920880810800a200005400080808040000002020600250500481040900e3028280000100800040000802081000001ac800418842080284124408a00000481018b2002800004000008180000b1201800000200⟩,
   ⟨[(11, 1), (3, 2), (2, 6)], .all,
     some 0x84c260349a44069148a4d06934984c269349a4d268341845229349a45028141a4c061341a0d249149a0c229349a0d260340a0d06134884d228149a4d22810920d069348a04228340a0d069349805261101a4c261300a4d068309a4d269309205260149805269149a0d268249a0c069309a4d229201a4422910980d268348a45221141a4d020341a4c268308a4d26114984c060349a4d269148a4d06934884c269341a4d268341a45069149a4d260349a4d26134184d269341a0c029349a05020149a0d26934984d22834804d229349a45069341a0c068240a0502914980c26034180d261300a4d069301a4d269309a0526814980d269349a0d268349a0c069309a4d269301a4426910184d068309a09261341a0d020341805268349a4d269308a4c028109a4d228309a4d06934884d269340a4d068341245069140a4c268349a4d26124184d261341a44069149a4d069349a4c269149a0d26834984d229349a45028141a0c061341a0d269149a0c228349a0d260340a4d029308a41029109a4c268108a0d069348a0c268349a0d069349805269101a4c261301a4d068309a0d261341a0d060349805249149a0d269309a0c029309a49229301a4526930984d268348a45221241a4d068341a4c268348a4d24134184c060349a45069148a4d06934984c269349a49268341845069349a4d06034124c06134180d269341a0c029349a05260349a0d06134984d22814884d228349a4d069340a00268340a0d02934980526110180d261300a4d069309a4c269209a0526014980d269349a0d248349a0c069301a4d269301a4426910184d068349a09261141a4d02034184c268348a4d26130884c008349a4d269349a4d069348845269341a4d068341a4506914824d268349a4d26134184d269341a44069349a4d021249a0d269349a0d26824984d229349a45028341a0c048341a0522914980c26034180d260300a4d029301a49069309a4c26814880d269348a0d268349a0c049349805269101a4c26910184d068309a0d261341a0d060341005269349a0d269309a4c028309a4d228309a4526934884d268340a4d061341a4d069141a4c268348a4d261341⟩,
   ⟨[(5, 2), (2, 8)], .all,
     some 0x882b18c63584631ac231852110c49188614882212423105231886918c6258c221a40310d6218c6900c6350c421ac6318d631886b0886340c620246310d201884918c20580430ac2318d621882b00c43580630ac4318d231846818463584631a463109421886800461580621a862185601886800c6148c63124631056218c2b18c41488631a4631052218c6910c63408630ac2108d4318c6918c61508431204318d4108c2908c41484621ac6318d2318c6a10c00588621ac63189021082b08443488621a4211850310c2910c60484231a4031090218c2b10c4158c620a0431092308c6b08c41504630a421101431882b08c43584631a04010d221842808c6148c620ac0118d021846a08c42500231ac03189221886b1844148c631282118d4118c4b1084348c2302c43185620886910c61584631a44110d030886b00443488621a40308d631886a10c40404221a4611852018c4b18c42484621a443109631886918c62488611ac41185631886b18c4358c620ac431856300c2b084435886302c6310d2118c4b00c415086312c031896018c4800c63408620204310d6218c6a10c42584611ac4318d6018c4b10c63480631ac6318d211800a18c41480610a40310d2008c4910023580231ac430816308c2b00c4348c4112443005011844818c6348c621a423109600880b10c4040c601a84318d2118c0b18c4240c63124231092318c6b18c63580620a801189010884900c6358c630a80308d611886b0846158c231a443185211884a00443484420ac2318d221886b10c62588231240010d401884908c6340c031a4421056110c6810c6158c630ac6310d601886b18c435886312c6308d631886908c23400631ac6118d411882918c634886212c4318d2208c6918c624886212c221816118c6b10c42480631a06310d63188691046348c621a46310d6118c2910c62500631a4431052318c6908863580621a42310d231846b08c03488220ac63189601840918c6250c631ac621852218c690806358c6102c43189631882810c2358863128631852218c2b10c4358c621a4231092018c0800463488631a0631892218c6910c63484601a00318d620886918c62484220a06300d231⟩,
   ⟨[(11, 2), (7, 1), (2, 3)], .all,
     some 0x42942a088130c4cb960858b91280cb112a509942e18b172850b970a449170a4cb902808a142a08b172858b14281c311081c8062c58394041cb110c0c2162858b822a58b962e589972058b112818b032c40a912210b142800b132e58b922c483062858b902c18a172858b952c003120a4c39728583970c5c3862e50b932e58b962a40a972058a932850b950e1c3142c08b102810b172650b930e549902218b1724483162c48b140814b162a40b952a083932244b950e109120a4ca912c00b142608a142a18b14085cb81081cb972c18a150a1cb110e1cb072858b17024cb972258115281811528183132c50b912a08b142800a1626581842c0cb162c5899020481932858a942c48b86084cb962058a960c5c2922a50a172e58b132a48a932c58a9228503952e18b142c08b952410b162e5cb970c449952a1cb962c5819626483940814b162a403972a48b960e44b102c103120a5c2052e103922e502942a089130c5cb96085cb912c08b110a189100e1cb1728503970a44b970a5cb9028188052a08b1728583052808b1128148162e581940c1cb170c0c21228489922858b922c58b972858b122818b120440a912210a162200b132a58b132c583962850b912e18a072c58b952c103120a5cb97084cb870c5cb962e50b932e583940854b972a58b072850a940e1c31024183102818b172e50b920e5439022089130c4c3962c48b94080431522509942a18b172044a970a149160a4ca902c08b142608b062a18b14081cb91081c9172c58b15081cb11061c2162858b12225cb8722589972818b152818b132c40b912a08b042800b122e58b922c483162c589902848a9728582952c00212084cb962858b960c5c3962e50a972e58b932a482832c58a922850b150e183142c08b152c10b162658b830c449112a18b172c481862e48b140814b162a40b952a48b820e44b142e10a120a5ca912c003102e582942a08b16085ca91005cb912c08b050a1ca100e1cb172850b970a4c3972a5cb0428188152a18b132850b952a08b112814a162e581942c0cb172c4c11228489922858a122c48b970848b962858b120c44a122a102172658b132a48a932c58a962850b952e18a152c48b952c10b160e5ca170c44b952c5cb962c589972e582940014b962a40b172248b940e1cb002c183120818b152e503922e5⟩,
   ⟨[(127, 1), (2, 6)], .bits 0x7d3217800160000aa0edd20000900053d83daa0000d0001083716dc00220004b76f88400030000b9940d2440031000dc05a0288001c000d3e9a8bc4003e000e16c883200056001fe1f5da580032004a6f863b5800080023e1028e840090001629840c7400c000ac8a1035f800c0000b704edc2800f800ae658c5cf00038019304c0301001000301723870f800c0074363d8a490005001a28c597a6000200794783b3014021009c1c6a7446400400a035d01e04c01800680405a02ec0280181c413aae2c00803bfd9556f7bc04e017b4e557848c000040a3d14bdf0c0ac0e0930803ae4004800757564092240200b34b45ae1eb805815353233092180280962220380198030372126700cdfc0081822e835ad4d005041bb3a515402429003a5a8d8f2e88020b0c126a9d3368010c534d190f8210101e1541dac186403c298ac6040f1e6c0203264f1c1b52802407526caea1985028102384c3a36860b441c3e900511d68548dd199580c0e44748bd90bb49ecda049b63fdb34b19fecd3ab4549558c1c59008982a504a2ba6056499d4c7b2504f544e7a1749cb337a72ed343390c6a1082b2fe400,
     some 0x8c021800215000888000001d000041634c409a91428101000802020608000000800444024408002100048024180021054090024189000002004042a08002020000015003100000104010027140060240c024000400040008000020a000000889084a10200888003000424c40804210011080000c1000484200241001001431422004402020001140094102040041040024402042040030800082022200800c004040600508000400250100000004081000c8000814044220c80248980208202010418210000000401001000000045040408204060000388100038000002003004804204c00044000004f0000400003081888509840402008001080008091260200400142001000106002120000208820080130c0002380004238240280040008e000400a80401021040018010501200088c50210008000080280280048000004110200080114010600500002101802202a000a040000020002800001288204c2040448800040060a0005000811b000a684402040442008a00802008012401238580060209004000865000000249400002040250102001010c4000242c7180c1122040a00071000a080480120012102600401000004004a4380800240222220410a070a0180000000100000100480210a04244001288121054000082458001104044080021100001601801a0180000c204481000000088400080000100000080000028008c0000050000120024006403100c000020000002a08020042180d050045080024004400140000000310838280430400c00000009818020306c206050001200008401002813000860082422b120440122080040a80400c0060044200000c800420020011c18048105100060c00001000600c84108a8000300c011c182022009800000818030048629c400801002100100022405c2800504b088c00000040002200400008100081146010408181100000004009080001420a200010088020080c001684a06000801800018303040000000004082020200402080000085000000006080104800000220804001c8000048000008a0000a480a8210008900200088008480000002000140422800025400200129026060002099001a04200000000000000a010010096210a004409000004200141201002023042308102010000840000824020041604020000100a00101001000d22000408800804400c08202021024818000000005508068000880000c004002300000400cc0261580000008184104854160108014402a01002800000000002f80e02804420001020208880200004041c1001019100890a0009100440000300400002020080049401020009040104042000028020060b08100000003000280020800820c0000046200000000000004400000010420010a450b100444000200000002482⟩,
   ⟨[(73, 1), (13, 1), (2, 3)], .all,
     some 0x5418b08484202421020c184e437219305004240621210d102a00421b200480cc06419001484283500a000c8200246181041022036408105482a013418b00802882701b00c884c0000089081802c06200a008068c14413a0950400136022041040c30200209800280560a1014000c1101980c402a820002a0c58424230101005064c2761a10c18280012021090860c1500010d800a40660320c800a42141a805000641001330c086081141b204082a41720920c580401441280d80644264010044844c03603904500403460b209c04a820408b051020c20619900104c003402305004a00260980c406a0176108015062c212108090802832613b0d8860c14210100884843460a80108660056033019064005210a0d4028003208009906043040800d102041420a1049062c0200a209406c0302122000024422600b01482280201a305904e825410204c82081061030cc8008260002015828425000304c06203500bb08400a831610108c048421411309d86e43260a108080c42421a3044008437402101100c832002108404a016001104004cc30218204106881020a904c806831600004104e0340191091000011211300d00a41140000d080c827412a081004c144083081866400413000100ac14212800182603301a805d8420054183080046024210a0c984cc3721830408424042121051822004213a011808c06418000004283500b000082002661810c1022836408105482e4134183000028827013004804c8020099088806c07208a000068c16413209404081360a2040840c31200209000680560a1084004c1101880d402ec21002a0c40424230121084064c2761b90c98284212031090068c15002105d00ac0660220c000a02141a005800241001330c006081141a204002a417209a04100401441380d8064024400004c844403603904400003460b209504a820409b0510204206191001048003402b040842000609004c06a01761000150620202110090842032612b054864c14210901884803460a800086e8046033011044004210a05002c0032080018860030408a0d80000152099045062c00008209c06c0322132000026422601301c02200201a304904a825400204582881061030c8800826001a015828425001304c06603500bb08000a8316109084048421418309586a41260a108480c42421a3054000435402b01980c830002908502a016001904000cc30210204406c81020a9054022831601005004e0340181018004013210300580e41140100c182c8274122080022c144083081866400413000500ac14212800182603301a8055042⟩,
   ⟨[(2, 13)], .bits 0x4829657e2889239169d064b220250a3560852b3b300d7357ca7061512209706985c00184919142610bab53214c1039f11000841c4510222e8f5c31001b88007410d2125d0a5031120f9263c5c6310a02021048460af10000440086a09500599401010280da3344a8606ef92404a01cc1582085884021c00824400675063c31e436222506e500104840cc64e8c911ca0a08e9482c38429890408144511dda60008129a73421801a0d612a60054e0910281b111a126830c80044a132a3ea008320460e100c4454901b3000180158099c0a48242748c009c014714c30e0b01040908c01e0983b341e00d42232340508a90010d0088ec416842056c1282bf11020038001308c0370f6038e80e2004f40d060120a06d650a00291018026c232b42c81423583ae70153020652121809ac905d8281203039161f85631c054e28990628a600c090a430b09410fdf002cae2912800050613148e03c17f10d88f00014e0400a9b06908bc83061116c2d3c29a0005809a913444081404244c7084100415185d6035c9a0049e0004fa13272213c0041c800e90084100003000041a298a02429182286056ee8ca,
     none⟩,
   ⟨[(47, 1), (11, 1), (3, 1), (2, 2)], .all,
     some 0xa64908820249149a05840a60a01229001145324844109b4824d82c209204809148028a09820220849a4126c161029808048a4006514892110004c22936030834c160244200a08a64108021b69049300841a60b00209005865324840109b48a4982c20530580914000ca2992422006da4526c06106982c048a4016184c921004349229260a0834c04024520032ca24108820269149a05841a40a0122900196532404410d24824d82c20820480904802cb29820220849a41268161029828048a4006504c12110026c229360308248060245000228a44808021a49049305841a60b01229005965320840109b48a4982c20d30580914802ca2992422084da4526c06106902c048a4016194c92100436d229240b0834c04024520032c244908820b69149b05841260a0122900096532484410524824982820830580904802cb29824220849a4126816102982804824004514c92110026d209360b08248120245200a28260808801a69049b05841a60b01229001965220844109348a4d80c20d30580910802822990420086ca4124c02106982c00824016194c12100426d229260b0834c160245200328a64908821b69149b0184126030122900186532484010d248a4982820830500914800c928904220809245268141069828048a4006594c92110426d209320b08248120241200b2ca60808821269049b05840a60201229001941224844009b08a4d80c00d30580914802822912020086da4124c02106982c00824016194c82100426d229260b0834c160245200b28a64908801b69149b01841a60b0122900584132484010d348a4902820d30100914800cb29124220829a45268161049828048a4002594c901104149209360a08204160241200b2ca60808821269049a05840a60a01209001945304844009b08a4d82c209201809148008a0992020006924124c14106982c048a4016594882100426d229360b0834c160245200a28a64108821369041301841a60b0022900586532484010db48a4982c20d30580914800cb0992422082da4526c06104980c048a40065948921104349229260a0820c16024520032c⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem range9Dense2_valid : range9Dense2.all (validBase 63000001 100000000 3385) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def range9Dense3 : List Base :=
  [⟨[(37, 1), (13, 1), (2, 4)], .all,
     some 0x8026033085802431402809800ac1640900d500202061b801100281420a901982041440ab001026037201901000cc0401a108c06041061300080024304113019802c21219a01404c02720b004806a81101030dc00a82100a101480ec3020a205580081101b900080a01421210d08660122083098004003218200980cc2161090c500a024013b019024015408a08182e025410a05082a405618105102ac02009a0dc80240500b3010868431019104184c00000190c1004c04610b084822805013009d82c81001aa001040c35012a08500841120390c0808815201204d04a403202801980803021980c8800c26000000c8608226033081842033402809804ec14008005502282061b809504281420a901d86041440ab0090228372019014028c2421a10c400441061300000064100113011842801219a01404800560a200002a811410309c04880140a105480ac10202205180481341b900c808016612109086203020030980000032182089808c2120090cd00a026013b051020035408808186a005400a01080a407218101102ac00409809c80400500b309082843301010018080020019081040c06610b004866805013001580881201aa045000c17012a005028415203b0c0828815601004d02e40120280598484342198080820c26000000c8208026033085802431402809800ac1640900d102202061b8011002814202901982041440ab001026837201901000cc0421a108c06041061300080020304113019802c21218a01404c02720b004806a81101030dc00a82100a101480ec3020a205580081101b900080a01461210d08660122083098004003218200980cc2161090c500a024013b019024015408a08182e025410a05082a407618105102ac02009a0dc8024050033090868431019104184c00000190c1004c04610b084862805013009d82c81001aa001040c35012a08500841120390c0808815201204d04a403202801980803421980c8800c26000000c8608226023081842033402809804ec14008005502280061b809504281420a901d86041440ab0090228372019014028c2421a10c400441061300000064100113011842801219a01404800560a200002a81141030dc04880140a105480ac10202205180481341b900c808016612109086203020030980000032182089808c2120090cd00a026013b051020035408808186a005400801080a407218101102ac00409809c80600500b309082843301010018080020019081044c06610b004866805013001d80881201aa045000c17002a005028415203b0c0828815601004d02e40120280598484342198080820c26001000c820⟩,
   ⟨[(23, 1), (19, 1), (2, 4)], .all,
     some 0xd188032902038064050c82011194323200454050e2082141010068300516210304020a0004109128192440628820f509022112801660060c400948103403202064500884a1b110022a020750410a080003418024b108182010d00420840940c92203144106a84015099420b300306200c24080a019010322804425048c001350143a82085040401a0401258840610086802104244a0641101822083d4200204420059801a3100612040f00c80a19140223282c64009a80a1d4104202020050200b2c42070004140108212250324800c51041e2120502250824400c188012102070064040c8a0111943632004d40506a082101010060300496210380021a0084109128192400628020f50902a132841220068c401908103c0320286450008ca19190026a028350410208080300802c3108142010500420848940c92203140107a04814089420b3003462004a4081e0190143228044650d8c801350143a02081040401a0c01658840a10082002104244a06491018a208354240a84ca1059801a3100252040700480a19140223286464001280a0d01042820200d060032c42070804340108212250324880c500412a12054265002cc00d188032902038064050c8a011194323200414050e2082141010068300596210304020a0004109128192440628820f50902a132801660060c400948103403202064500884a1b110022a028750410a080003418024b108182010d00420840940c92203144106a84015099420b300306200c24080a019010322804425048c001350143a82085040401a0401258040610086802104204a06491018a2083d4200204420059801a3100612040f00c80a19140223286c60008a80a1d4104202020050200b2442030004340108212250324800c51041ea120502250824400c188012102070064040c8a0111943632004d40506a082101010060300496210384021a0084109128192440628020f50902a132841620068c401948103c0320286450088ca19190026a028350410208080301802c3108142010500420848940c92203140107a04815089400b3003462004a4081e0190143228044650d8c801350143a02080040401a0c01658840a10082002104244a06491018a208354240a84ca1059801a3100252040700480819140223286464001280a1d01042820200c0600b2c420708043001082122503240804500412a12054265002cc⟩,
   ⟨[(67, 1), (3, 1), (2, 5)], .bits 0x40201008140201a09249048040201028164a0120924904824020100814420120d049048240201008044301a09049248241201008140301a0d04924824120102804022520906924824120900804020120d048248241209028040221209048248241209068040205b09048249241209048040201a0d068249241209068340a01a0d048241241209048240201309068241a41209048241a0520d06834124920904834120122986824124d20904824120d20d86825120d60b04824128d20b05825128d20b14834128924b04c35160d26b04834160926b068a4120966b0482c320d249378241a0b44905c241609269248341a1d0690482c120b66b249343e0944b248a41f2926934925320b44966c34520f24b3492e9a0b45a26824522b2492492c92890ca24a24120f7c934924d24906874924522feddb49a4934d07a2db25130d26f249a5974d6ca25b76170924d64924936b25a3416632a934d24924d24f24967566b329a6fa692c92ed66964724b2193492dd26f2cd3c92c96ed68da5927b27da4b34964f70be8b64d2c934d66966b25964975d2693e92d9a6966b2cb2cbf4b26d2c924b2696fb,
     some 0x2880480100580c100140164800925940800821a2c04022184002402510880c220804801804104924800045128101001108000900121865120304025005960804824020000920b01040820001900944020100028120000944020b20001104841800040100024804a20940844100101165a20924900000825824040021800104060304a4d020004801b28004124a0000502c020000104000920120864160304024004928024944000240948900000861004900148120100820020004340120920101100800000204108024805a2094180c040100104020821840800a24804040020800360025204a2506020080092800092400400502516000010c00182006000522010102104584082092002022084080000086100d100900128149820120264904124928100104b0480800410002000c80094000c10090110480092080080000182c00100180016006430482c24080480032400092080400402416000110000100014082414010502404c960804964020020920b01008820004901904120808820120024904124a00100004b0480000410002480482114584410094122480092580000920402424102180000404c10484522080480192410492880400010410000010420082012082532000502400112002490502002096010000806000d90190402094082800022cb44124b0010130480480000410002480402090584014010012500090594080082402c00002084034406410482106080080882510492420400410006100900400192012002422110002400c160020924020020128b0904880000d10020c100148020020060b04124b2810110490404820430804400182094880014090036182092594080082582004002080030402130482004080400092500492400400d02d12100810c20092022080500110400404492002412400002812080000082100d100b04120901800020024b40104920101100304840004100064809821904a44100800124a20924040800824a0400002100012406510400402080480092410482400400012516000110c200220360824061105004001908824920020028820901000821001101944120940800128024804104028100104005808004⟩,
   ⟨[(47, 1), (11, 1), (2, 4)], .bits 0x408003104000080009110004082020008408010100004000008000080191002400200400001066000a8104000284a00000000800001000000011000000084d200020008c0000010c08100100002808000d04601c0800e020201000080008001100102800800000000084000120204010000040104a10220c002005500200200002600440c0800800002c0b00008000800480a000000500014420021420000088400d01104004091003008800001042048050608004080808430000804410220000018000014444010000400008002900000883100a8842490148a10100b40620482909240482600080512246000480590100001001000110c1004900041007008000410808000c000220000280000000002404804010018041000100081202840030086a898000200010840240106000088422000090004cc010004200212601030089a44d1005002090801684c809582064680004088600020c20b98c342044801008010831208405042c00c910030018010404801008002180224290080c2049624481923001000001000608600854001040086d02c600002205201a883a400094c00402040,
     none⟩,
   ⟨[(29, 1), (17, 1), (2, 4)], .bits 0x4200410001468800082000209100000880481a620808d200004681021802880080244008c108030080400a00084810004208c14a1006004888300006d10018048800c214402a81101308090008200208d1184048110a181080008018020c802a08048840422408424128c148884a0a1602608a0040c2800a0a6280901038426a4130091808008ac6420a43989200100c021002701b000100410a18160058020a08469192c2420948100642189890d28411840a0482d80600016280a2014c8908185e0204408a000411844254c4608d24d488484c0ba48558cb3a082051b88b0840588a021612ca9217c68f0a55261a3a010c25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004bd0f1d0fd96cc1279264230acd0f16464c4212247d47780a9f288c201090ad00c24c422e678884b2d061214cc380c9c650fad290dc451db42413cc7ca594319ee8ed39d4311c4c60934f248ca7150ca270c0c30034c71044,
     none⟩,
   ⟨[(31, 1), (11, 1), (5, 1), (2, 2)], .all,
     some 0xa02848c28520031282a1216b00c2048c2b0004b405091a40a00042505420ac60184090846010968081230a04800c4a0a80958c43081230a80212d01020614280008901108235886100460180421802848d28120031282a1052b10c2048c230094b4050912502000221044202d421840918560129680a0234a1000044a0884108c43081230ac0212c014246940900189415092958821024614800a5a02840c20520030082a1216b0082048c2b00843005091a40a40062505420ad621840808420109600a1230a14000c4a0a80958c43081230ac0212d01024614280018941108231886102461100421a02848d28120031282a1252b10c2008c220094b401091a10a000221044202d221840918560128680a0234800000c4a0a8414ac43081230ac0250d01424694090008841509231882102441580025802008c28420011082a1246b00c2008c2b0084b005011a40a400625054242d620040918420029680a1230a14800c4a0a8405ac41081230ac0012d014246942800109415082b1886102461180425a02040c28120031282a1256b10c2008c2a0094b405081850a00022404420ad621840918160128600a1224a04000c4a0a8414ac42081230ac0252d014246940800088411092b58861024615800a5a02808d2840001128221046310c2048c2b0084b005091a50a40062505424ad620840118500029680a1030014800c0a0a8485ac03081030ac0012d014246902900189415082b5886102421180425802048c28120031282a0256310c2048c2b0084b404081850a000225044208d621840118460108680a1234a04800c4a0a8414ac430802308c0252d004244942800088411080b58861024615804a1a02808d2800003128221042310c2048c2b00843404091a502400621054248562084091856002960080230a14800c020a8481ac03080230ac0212c014046802900189415090b58801020210804a5a02848828500031282a0056b1042048c2b0004b404091850a00062505420ac621840918460108680a1030a04800c4a0a8495ac43080230880250d014206142800088411082b48861024615804a1a02808d20100031282a1052b10c2040c2b0094b405091a502400221044248c62084091056000968080234a10800442088491ac03081230ac0212c014246902900189415090b58821004614800a5⟩,
   ⟨[(71, 1), (13, 1), (2, 3)], .all,
     some 0x1441000c106e0122003090006c34402b05086000001a2088868c10602800480241241820c480003320a3081842012203104d86a43021130400628304082040068817013108d0428044101010062422212808006240440b00080024002081085006802208005d826025012104d002432603100002802201330c8024402613000c86000540a10c000003501210d1820c05003b0048248304189000062410210108502440760990d086042240010d506001140900d002a026610a08100882061300c484242701000d080a8120000000800415211a01c00441101ab048042021208a001860c06203005104003021a0048800422000b0d100ac15218001006a02221a305080a00121090410608312000044820420410a04800ec1361a10d0844c1021ba08102201301a2015044c234102011000c24010908004a02000b1010020012000100182a423402a018822037208009400241340030c180c40200a2080064431001100184400121a201482a430002004504043420a301400642120920c00624000119011840c21400100c822c3501810888204360102045026030003a090842821002200084c031011101404003720220500200012001044846805002104406a4110128014802801619301080401041100d90420122013090002434402b05486000401a8090820414202001d04241241120448000332023080842812203b04404a434211304002e030408a04c06001541330850420044103098022423213008002e40500b004000240060a900d00a00600880d18220250129045002c32003101002082001a30d4020402613000186880520a90c00080314111051028405000b08402403001890000664144103004020403209b0d482842200810590208114098051026826211a0850080202120044846427010004c80a0160090004800c11210a01500841101b304404a025209a005864402203005104403661b8040804c26001309100a414218000006282421a305180a007600904106403120000cc828c20010a04080241321a9040840410213204102281301a005c04c421410a011040424018108c046020012901502c01000090008224234038010822031609809404a411000b0c980040600a2088068c35009100984c001612201582a43000200d404c43460a301400ac2120920c90624000181041840421009101182643521a1001820437418204502203440a20918460214022081800031011909c040032202a04802400120030548420054031040026c100128094826000218301080c⟩,
   ⟨[(17, 1), (3, 1), (2, 7)], .bits 0x4900b00920100920120124020124024024804024804804900804900900960100920120124028124024025804834904806900b049203009301a092402012402412480402480482490080c900906920100920120924020124024124804024904824b0080c920b04930500d24160924020325824124804024b04824900e04920906930100934120924024126824124905824900824920904920105d34120f24020925864324804164904824b00a34921b04920506926120924020924824124904124904824920824920904924104d26120924820d248261269041249068249a0824920904924104924120924c24da4d24124904924d208249209249241049241249248209248249249041249049249208249a0924924104924124924820924d24924d04124924924920c2492492c9261049349a492482092492496490412eb24d34930824964d24b2412492492496592492490692492cb24960d34da49249245b59249a4d268e4b249249249c4924b24924920b259b4964d341669269a6926924b24924924b2492dd2692492692592492c924925d24924b249269649249369249249249249649249,
     none⟩,
   ⟨[(97, 1), (11, 1), (2, 3)], .bits 0x8000000020040000800000810000000002000420e00010000004100400000020000000000020c0000020000260000300050001000000004000000104c0000000010000400000048401000020000010020000000000000000005000010002002000804000010000400000010000000000100004000000008102000000c1014422011000009001000000000100300000002020052000200080040010400000406100000001040042200001000210020000000004010080008000000000041001000000850010401003000020008011000000000040000002000000006004029000020000100010000000000510500010000004044401038040000000000000020000009000128040240200800000024004400000008000000000240100000000808001804580008040080402001090005c0000000e20040d0020080000592000022002134040c000000a0400028008000000000002210c000000514044000004c00000040002000080000000028080a040128240040030200c000410230008000440010000130004180000024000490124000880001000201000981800100040500000,
     none⟩,
   ⟨[(43, 1), (5, 1), (2, 5)], .all,
     some 0x2c40108494ad0b0204b08d415046b4012a0a0084886300c010894a18802109291a060429611ac2a08d680054140129108601802112943120421052b42c0812823585411ad004a8280242218d0300422528420084208548581025846b0a8235800950500424431a0600844a12c40108414ad030214b08d611046b4002a000090886340c010884a5890210829581604296118c2208c68025414012810c68180211294b120421252b42c0850c23584411ad000a8280052218d020040252962408420a4685810a4846b0a82318000505004a443180600844250c481084148d0b0214b08d61404620002a0a0094084340c000894a589021092958160409611882208d60021410010910c68100211294a100421252a00c0852422585411ac004a8200252218d030042252962408424a5605800a5846b0a02252009504004a443080600044a52c48108494ac0a0014b08c615046b0012a0a0094886300c010894a109021092952160429611ac2a08d60005410002910c681802110943120421052b02c0052c231854110d004a82002502184030042252862008424a5605010a58463088235a009505004a4431a0600844a52c48108494ac0b0204008d615046b4010a0a0000886300c010894a18802109295a060429610ac2808d60024414012910c601802112843120421252342c0852c235854118d00088200200210d030042252962008424a568181025046b0882318001501004a0431a0400844a52c40108494ad0b0214b08561504434002208009408614080108942589021082958140429611882a08c68025414012010c68180211294b120421252b42c0052c23584411ac000a8280252218d020042212962408424a5485810a5846a0a82318001504004a043180600844a50c48108414a90b0214b08d61104630012a0800940863408010894a58902109294a160429011ac2208c68025410012910c68100211294a100421242a42c0852c23105411ac00428080052218d030042250862408424a5685810a184630a8235a00950400084431a0600844a50c48108494a80a0214b08c615046b0012a0a0094886300c010894a50902109215a160408611ac2a08d60005410002910868180211294b100421252b4280812c235854118c004a8200250218c030042252862008424a5601810a184630a8235a00950400084421a0400844a5⟩,
   ⟨[(23, 1), (11, 1), (7, 1), (2, 2)], .all,
     some 0x80950840a13285c205060888004180142008316240ca0420549142c1028506440120c00911041cb12065021022482150810383220490600588820c589032a108150050b840a1818102483002c441072c480950840293281c2050c0c00024180162208396240ca8420509940e1008704440020c00b10041c31206542102848a160014303020010600588020e589020a108152650104081c19100481002c441062c481950840a11285c205060c88104180120008316040488420549942c1028306440120400b11001cb120654210224c2150814183220490600588820c4890228108052450b04081c181024830024441062c480950840293081c2050e0c001241801622083962404a8420549940e1028600440920800310041c31206102100a4ca170814302000090600588020e589030a108152650384080c11100483002c441062c481150840a132858204040c88104180160008312240408420548942c1028706440120400b110418b120254210284ca170814083220010600508800c5890328108152450a040a1c190024830024441072c481140840a92081c2040e0880124180162208316240ca8420541942e1028604040920c00b10041cb1206542100a4ca070804303000090600588000e589032a108142650280021c11100083002c401060c481150840a1228582040c0c0800418016200831624082842054994041020706440120400b110418b120254210284ca170814182220410400480020c5810328108152650b040a14191004830024440072c48195084089308542050e0c881241801622083162408a0420541142e0020706040920c009110418b1202542100a4ca070814383000090600588820e589032a1081426503840a1411100082000c400070c481940840a1228582050c0808004180162008396240c2842054994041020306440120c00b110418b1204542102844a160814103220410600580020c5890102108152650b040a1c19100481002c401072c4819508408932854205020c880241801622083162408a042014914281028706400920c00911041cb1204542100a482070810382200490600588820e589012a1081506503840a0801102483002c401070c481850840293285c2050c0c00024100162000396240c28420509940a1028704440020c00b1104183120454210284ca160810303220410600588020c589000a1081526509040a1c19100481002c441062c4⟩,
   ⟨[(67, 1), (2, 7)], .bits 0x100000008000100020004000000010080000000000000001800001104000410800012800080410000000000008100000800040000800004020000410110000000008000000800020020000000000800000000000682000088200000000000340400000200200000000080004080100084000000000000283008004000000900010000080000000800000008000040004408020001020000800004600000000004000000008200000a000000000400011008840008825002000820000000014002000000400200408081004002000000000000002020000400000440000008008000000100000800000004080080001000010000010000002000002200048000200000020040001000000800000800000000000000020000090200200000410020000000000010008000040001000002000010000000080000000010001020000000000040a00100005010100000025000000080000000000001000000c0040000000000200200012000004800080020000100000100008008000000000100001c0014000004a00240000000000100000000904808000100020400000000000000000008,
     none⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem range9Dense3_valid : range9Dense3.all (validBase 63000001 100000000 3385) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def range9Dense4 : List Base :=
  [⟨[(103, 1), (11, 1), (3, 1), (2, 1)], .bits 0x100924000924020904024900024920824100924000924820904024900024900824100824000924020904020900024900824100824100924020904020904024900824100824100924000924020904124900024900824104924000b24820904124900024920824106924000924820904124900024920824104924000924820904124904024920824104924100924820904124904024920824900924104924820924024904124920824920924104924820924824904124920c24920824104924020924820904124900824920824104924120924820904124904824920824104924100924820924124904124920824904924104924820924924904124920824924924104924820924924904124920824924924104924820924924904124924824924924104924d209249249041249248249209249459249249248249241249249249209249249249249248249249249249249a09249249241249248209249249049249208249249241249249209249249049249248249249241249249209249249241249249249249249049249249249249249249249249249249249249249249249249249249249249,
     none⟩,
   ⟨[(83, 1), (5, 1), (2, 4)], .all,
     some 0xd080ac091080218c281056310d43121401210112c280292a124680ac60105030856b0ac010054a125201082b48d010002942c225a10158122100431850248c221a8620080a420205850812d0a48d0118c025a0610ad61181200a9424844a105691a020005281804b4202b02400008630a04958c4350c48501480044b0a10a1a9091a02b1804900c2118c230040152809489420ad23404000a50308968005604884010c610092b1886a1890a02900089210010b10923005630096818423585604802a10129128411a068080010a12112d080ac091080218c281252310d43101005210112c204096a5246008c2012d030852b48c0900502125225082b08d010002140c221a1011812010043181020ac621a8624280a400221840852d4848c0158c021806108d69581200a9400a40a105691a020005285840b4202b02442008630804118c4310c48101484040b0810a589491802b1804340c215ad2b02401108490894208d23404000850b08968405604880010c614092b1886a1890202908089614214b5292340561009281842b1a56008028509211284158468080014a16110d080ac091080218c281056310d43121401210112c280296a124280ac6010d030856b0ac090054a104221082b48d010002902c205a1015812210043185024ac621a8620080a420205850012d0a48d0118c025a0610ad61181200a9424844a105691a020005281844b4202b02402008630a04958c0350c40501480044b0a10a1a9091a02b1804900c211ad230040152809489420ad23004000a50308968405604884010c210092b1886a1890a00908089610010b1292300563009601842b584604802a10929108411a468080010a02112d080ac091080218c201252310d03101005210112c2042968524600ac2012d030856b48c0900502125225082308d010002140c221a1015812210043185020ac621a8624280a000225850852d4a48d0158c021806108d29581200a8400a40a105691a02000428584030202b02442008630804118c4350c48101484040b0810a5a9491802b18043408215ad2b02001508490894208d23404000850908968405600880010861409291886a1890002908089614214b5292340563008281842b1a56008028509211284158468080014a1611⟩,
   ⟨[(67, 1), (7, 1), (2, 4)], .bits 0x1000008000040000200081020408100000000004000020408102040810000080000400002042810204081000008000040000a4008102040810200080000400800000810a040800240080000400002000810204081000008000040000a004810204081020008000040000a0008002040810000081000400002002810204081020008100040000210880020408102040810004040020008102040c102041810006040000008108440800204081000400006400810014001020608100040c00a00481000408102040010004080028008500040c502060a1000408046820810004081020408100040800086081000404002060410084086020008500060c50a0c281820c08002a4081081e083028408002040801a0408100800040a04481420408002040830204080020400102060ca120628502050e4020428103040801a048a102840a012804814226080400408002040c082000814204080420c0854006081040c080020c08000000810304021421c18002040810204081020c0910207085061d4210280080020c081020409106050814e3408302062c00204201c20d0ad420248102010810704,
     none⟩,
   ⟨[(23, 1), (11, 1), (3, 1), (2, 3)], .all,
     some 0xa0d10900cb2086926506884804580434922824424030c821b49141a20205144105a48a0d10902cb2086d265068848065904369228344240208820a49941a0120106400d248a0d10902c320849265048048065804369328344240a2c82124984122120586410da4c20d00900832006c245068048165904249228244240b2880134904122120586400da4ca0d009004b0082d22506884804580406922824424032c821b49141a2120496410da4ca0910102cb2086d265068848065904369228344240208820b49941a00205164105248a0d10902c22084d265048848065900349328344240a2c820249941a2120186010ca4c20d00902c32086d245068048165104061328244240b2c82134904122120586400da48a0d00900ca2006c24506884816090026922824424032c821b49140a21200960009a4ca0910100cb2086d26506884804590434922834424030c821b49941a20205164105a48a0d10902c22084d265068848061904169208344240a08820a4994180120186010da4ca0d10902c32084d245048048165904269328244240a2c82134984122120584410da4c20d00900ca2006c245068848161904269228244240328021b4904022120196000da4ca0d10900cb2086926506884804580416920824424030c821b4914182020596410da4ca0910102cb2086d265068848065904369228344240208820b49941a0020106400d248a0d10902c320849265048848065804369328344240a2c82024994122120186010ca4c20d00902832086c245068048165104269308244240b2882134904122120586400da48a0d009004a2086c22506884806080426922824424032c821b49140a21200960109a4ca0910102cb2086d26506884806590436922834424020c800b49941a20205164105248a0d10902c20080d265048848061900369308344240a2c820a49941a2120186010da4c20d10902c32086d245048048165904261328244240b2c82134984122120586410da4c20d00900ca2006c24506884816190026922824424032c021b49040a2120096000da4c⟩,
   ⟨[(47, 1), (5, 1), (2, 5)], .bits 0x1004010000000001084010842100000000210040008001000000000108401004210000000020080210802000000004210002100420000000000008421084000000000421080200802100000080210802008020000000002108420084010000000001006210042000001004210840000400000000842108401004200000100421004010840000020084210840008020000010002108020084000002008021004200002000000080210000900401000200042008421000200040108021080210040108020084210800008220014010042108021004010802008421004210002100401084210802100401080010840108421080010000108000004210042008021084200802000021000010842108001004210800108401004200000500421084210840100401000200802108422084210040008401084210842100121000210050000020004200840100001004010812008421080200840100401004210840908421080210842100421080000002108421084210840108401084210202108421000210802008421084000042108421004210000108420004010842108400004210802108401004,
     none⟩,
   ⟨[(23, 2), (2, 4)], .list [5, 25, 28, 62, 63, 65, 67, 127, 147, 150, 171, 175, 202, 218, 221, 225, 245, 249, 260, 263, 288, 330, 331, 338, 351, 375, 431, 447, 453, 481, 509, 511, 639, 644, 647, 652, 672, 674, 741, 751, 753, 825, 847, 894, 900, 912, 943, 958, 995, 1097, 1112, 1113, 1148, 1155, 1159, 1166, 1189, 1235, 1263, 1269, 1285, 1288, 1310, 1388, 1412, 1432, 1491, 1503, 1573, 1596, 1604, 1608, 1612, 1629, 1635, 1660, 1664, 1773, 1776, 1780, 1848, 1884, 1902, 1954, 1961, 1988, 1989, 2029, 2056, 2081, 2120, 2149, 2158, 2181, 2194, 2200, 2210, 2226, 2256, 2259, 2276, 2304, 2309, 2313, 2351, 2376, 2416, 2421, 2484, 2537, 2576, 2591, 2592, 2627, 2643, 2703, 2725, 2747, 2753, 2773, 2779, 2785, 2827, 2850, 2882, 2883, 2944, 2965, 2980, 2992, 3059, 3157, 3171, 3264, 3285, 3312, 3323, 3360],
     none⟩,
   ⟨[(31, 1), (7, 1), (2, 5)], .all,
     some 0x42100850806081838020002110c04a962a008900450111280c0050e048042840b800c0811000108060044a150204802280090406003170840216205c0060c088010a403000a58a800040114244c202001ca042010b102e103070440005221801408540932208a10261018206582100850817081838220042100c002142a00912045000228081042a108042c40a840c1401002048860250b150244982284091404083960a40216205c0060c008000a403010a58a810440114200020300003052010a100a10207004000422180042c540922608a0226501820c0c0100858815081810220002010c040042a048130450913280c1032a148042c40b840c1c110021088602143140040882284099404080930a40216205c2060c008000a443002a18a80224c1142448a030414b842000b102e10306044008420180152c500932008a120650000085c2800858814001830220002910c0029628000120450813280c0072e108042c403800c1801002108860254315000c982284899404081970240216201820606088010a442002a50a812248114244ca0200148852010b102c003030440085221808520540122008a1224501000e5c2900858817081830220042910800a822804193045091228081072a008042c40a840c1c11000148060244b150048982284819406082150a4001620542060e0880008403012a58a80264c1142008a010418b050010a102810306044008422180952c540112408a022450100065c2900858817081838220002900c04a962a048900450913280c10226148042840b040c1c10000100840054b140048802280898406003900a4021420542060e0880108443002a58a00224c114044ca02040cb842010b102e10307044000522180942c500112008a12241018006502900058816081828220002110c00a962a00990045081308040072c100042c40b040c1c01000148860050915004c90228488140200385084021420582060e0880008443012858a012448114004ca03001ca8520109102e10307004000420100852c540102608a1024501820c142900850817081838020042110804a862a049910450112080810708148042c40b040c1c11000148860014b140240902284891406002970040214205c2060e0880008443010018a8024441142448a03041cb852010a102e00306044000422180110c540012608a0026501820a5⟩,
   ⟨[(17, 1), (2, 9)], .list [13, 125, 141, 168, 193, 218, 248, 323, 333, 339, 343, 429, 437, 454, 480, 490, 502, 514, 519, 541, 581, 608, 613, 657, 667, 676, 692, 714, 720, 722, 724, 742, 771, 821, 851, 877, 897, 917, 1011, 1114, 1205, 1215, 1249, 1286, 1302, 1420, 1431, 1441, 1454, 1499, 1501, 1526, 1673, 1736, 1745, 1780, 1784, 1821, 1897, 1937, 1975, 2059, 2094, 2134, 2177, 2215, 2229, 2240, 2350, 2357, 2412, 2429, 2544, 2593, 2596, 2614, 2644, 2650, 2672, 2674, 2755, 2763, 2773, 2803, 2880, 3048, 3064, 3065, 3106, 3116, 3150],
     none⟩,
   ⟨[(53, 1), (11, 1), (3, 1), (2, 2)], .bits 0x208040248008048248000248200208240208048048048048248000248200208240000048040048040208000208200208040208048048048000248200208000208040200048048248000248200208040208000248048048248000248000208040208048248008008248000208200208240208048248048048240000248200208240208048248040048248200248200208240208008240248048248200048040208240248048248248048248200248240208248248048048248048248200248240208048248008048248000248001201241209048249048009248201249201201241209048249248009249201249249209241249048249248049249201249241201249249008249208048249201249241209249249049209240049249201249241209248249049249248249249201209241209248249248249249249249249249241249248249241241249249249249241249249248249249049249049049241209249248049249248049249241249249209249241048249248249249201249201209249249249249249209249249249248209249249249249249249249249249241249249249249,
     none⟩,
   ⟨[(17, 1), (11, 1), (5, 1), (2, 3)], .bits 0x400004000000008420080000040008000084000800108020000000042000401004000800000420004010800008001080200800008020004000040000401084200800000420084010840008401000200000008420000000040108000080200840108400000010840108001080210000000421004010842008000000210000108001080010002100001084200040000401080010842008401004200800008421080010802100401084200040108401080000802008401080000040108421080010802100400004210000100420084000042108401084011840108021080010840108401000000800008420084000802008401084210040000021004010802000401080210800008421084010840108401084210000000421084000042008401004200840100001004000802008001080210040008000084200842008421084010842100420084200842008420084010842108020004010842108020080210842108000104200842108020004210842100421084210040008421080210800108421004210002100021084200040108421084210802100421084210842008421084210802108421080,
     none⟩,
   ⟨[(101, 1), (11, 1), (2, 3)], .list [47, 75, 85, 99, 109, 209, 225, 260, 272, 285, 319, 443, 449, 527, 566, 567, 576, 616, 642, 648, 651, 677, 785, 806, 836, 879, 940, 987, 990, 1039, 1062, 1149, 1154, 1159, 1226, 1271, 1343, 1435, 1470, 1525, 1551, 1576, 1584, 1594, 1599, 1648, 1675, 1723, 1744, 1787, 1798, 1942, 2026, 2051, 2062, 2106, 2167, 2253, 2384, 2427, 2477, 2518, 2552, 2571, 2598, 2638, 2643, 2709, 2792, 2826, 2933, 2999, 3149, 3189, 3294, 3320, 3362],
     none⟩,
   ⟨[(103, 1), (11, 1), (2, 3)], .list [6, 63, 85, 94, 184, 232, 243, 324, 327, 336, 399, 440, 461, 466, 561, 599, 673, 681, 742, 800, 825, 940, 1022, 1027, 1046, 1054, 1209, 1222, 1223, 1237, 1258, 1259, 1315, 1362, 1398, 1400, 1407, 1461, 1469, 1531, 1597, 1637, 1649, 1657, 1856, 1886, 1905, 2014, 2081, 2139, 2174, 2186, 2216, 2293, 2310, 2409, 2416, 2519, 2562, 2617, 2749, 2760, 2795, 2817, 2862, 2891, 2897, 2971, 3079, 3104, 3114, 3120, 3126, 3222, 3333, 3365],
     none⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem range9Dense4_valid : range9Dense4.all (validBase 63000001 100000000 3385) = true := by
  decide +kernel

private def range9Dense : List Base := range9Dense1 ++ range9Dense2 ++ range9Dense3 ++ range9Dense4

private theorem range9Dense_valid : range9Dense.all (validBase 63000001 100000000 3385) = true := by
  simp [range9Dense, range9Dense1_valid, range9Dense2_valid, range9Dense3_valid, range9Dense4_valid]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def range9Tail1 : List Base :=
  [⟨[(5, 2), (3, 3), (2, 3)], .all, none⟩,
   ⟨[(13, 1), (7, 1), (5, 1), (3, 1), (2, 2)], .all, none⟩,
   ⟨[(11, 1), (7, 1), (3, 2), (2, 3)], .all, none⟩,
   ⟨[(17, 1), (7, 1), (3, 1), (2, 4)], .all, none⟩,
   ⟨[(5, 1), (3, 2), (2, 7)], .all, none⟩,
   ⟨[(11, 1), (5, 1), (3, 3), (2, 2)], .all, none⟩,
   ⟨[(5, 3), (3, 1), (2, 4)], .all, none⟩,
   ⟨[(7, 1), (3, 3), (2, 5)], .all, none⟩,
   ⟨[(101, 1), (5, 1), (3, 1), (2, 2)], .all, none⟩,
   ⟨[(13, 2), (3, 2), (2, 2)], .all, none⟩,
   ⟨[(73, 1), (7, 1), (3, 1), (2, 2)], .all, none⟩,
   ⟨[(19, 1), (3, 4), (2, 2)], .all, none⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem range9Tail1_valid : range9Tail1.all (validBase 63000001 100000000 3385) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def range9Tail2 : List Base :=
  [⟨[(11, 1), (7, 1), (5, 1), (2, 4)], .all, none⟩,
   ⟨[(103, 1), (5, 1), (3, 1), (2, 2)], .all, none⟩,
   ⟨[(43, 1), (3, 2), (2, 4)], .all, none⟩,
   ⟨[(29, 1), (3, 3), (2, 3)], .all, none⟩,
   ⟨[(19, 1), (11, 1), (5, 1), (3, 1), (2, 1)], .all, none⟩,
   ⟨[(31, 1), (17, 1), (3, 1), (2, 2)], .all, none⟩,
   ⟨[(53, 1), (5, 1), (3, 1), (2, 3)], .all, none⟩,
   ⟨[(59, 1), (3, 3), (2, 2)], .all, none⟩,
   ⟨[(41, 1), (13, 1), (3, 1), (2, 2)], .all, none⟩,
   ⟨[(89, 1), (3, 2), (2, 3)], .all, none⟩,
   ⟨[(23, 1), (7, 1), (5, 1), (2, 3)], .all, none⟩,
   ⟨[(11, 1), (7, 2), (3, 1), (2, 2)], .all, none⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem range9Tail2_valid : range9Tail2.all (validBase 63000001 100000000 3385) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def range9Tail3 : List Base :=
  [⟨[(11, 2), (3, 3), (2, 1)], .all, none⟩,
   ⟨[(41, 1), (5, 1), (2, 5)], .all, none⟩,
   ⟨[(47, 1), (7, 1), (5, 1), (2, 2)], .all, none⟩,
   ⟨[(29, 1), (19, 1), (3, 1), (2, 2)], .all, none⟩,
   ⟨[(17, 1), (7, 2), (2, 3)], .all, none⟩,
   ⟨[(43, 1), (13, 1), (3, 1), (2, 2)], .all, none⟩,
   ⟨[(13, 2), (5, 1), (2, 3)], .all, none⟩,
   ⟨[(23, 1), (7, 2), (3, 1), (2, 1)], .all, none⟩,
   ⟨[(47, 1), (3, 2), (2, 4)], .all, none⟩,
   ⟨[(17, 1), (5, 2), (2, 4)], .all, none⟩,
   ⟨[(71, 1), (3, 1), (2, 5)], .all, none⟩,
   ⟨[(61, 1), (7, 1), (2, 4)], .all, none⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem range9Tail3_valid : range9Tail3.all (validBase 63000001 100000000 3385) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def range9Tail4 : List Base :=
  [⟨[(7, 3), (5, 1), (2, 2)], .all, none⟩,
   ⟨[(13, 1), (11, 1), (3, 1), (2, 4)], .all, none⟩,
   ⟨[(19, 1), (13, 1), (7, 1), (2, 2)], .all, none⟩,
   ⟨[(17, 2), (3, 1), (2, 3)], .all, none⟩,
   ⟨[(89, 1), (13, 1), (3, 1), (2, 1)], .all, none⟩,
   ⟨[(73, 1), (3, 1), (2, 5)], .all, none⟩,
   ⟨[(107, 1), (11, 1), (3, 1), (2, 1)], .all, none⟩,
   ⟨[(71, 1), (5, 2), (2, 2)], .all, none⟩,
   ⟨[(37, 1), (3, 1), (2, 6)], .all, none⟩,
   ⟨[(89, 1), (5, 1), (2, 4)], .all, none⟩,
   ⟨[(109, 1), (11, 1), (3, 1), (2, 1)], .all, none⟩,
   ⟨[(19, 2), (5, 1), (2, 2)], .all, none⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem range9Tail4_valid : range9Tail4.all (validBase 63000001 100000000 3385) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def range9Tail5 : List Base :=
  [⟨[(37, 1), (7, 2), (2, 2)], .all, none⟩,
   ⟨[(19, 1), (3, 1), (2, 7)], .all, none⟩,
   ⟨[(73, 1), (5, 2), (2, 2)], .all, none⟩,
   ⟨[(23, 1), (5, 1), (2, 6)], .all, none⟩,
   ⟨[(37, 1), (5, 2), (2, 3)], .all, none⟩,
   ⟨[(19, 1), (7, 2), (2, 3)], .all, none⟩,
   ⟨[(79, 1), (3, 1), (2, 5)], .all, none⟩,
   ⟨[(17, 1), (7, 1), (2, 6)], .all, none⟩,
   ⟨[(97, 1), (5, 1), (2, 4)], .all, none⟩,
   ⟨[(23, 1), (17, 1), (5, 1), (2, 2)], .all, none⟩,
   ⟨[(41, 1), (3, 1), (2, 6)], .all, none⟩,
   ⟨[(19, 1), (13, 1), (2, 5)], .all, none⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem range9Tail5_valid : range9Tail5.all (validBase 63000001 100000000 3385) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def range9Tail6 : List Base :=
  [⟨[(71, 1), (7, 1), (2, 4)], .all, none⟩,
   ⟨[(11, 3), (3, 1), (2, 1)], .all, none⟩,
   ⟨[(5, 3), (2, 6)], .all, none⟩,
   ⟨[(13, 1), (11, 1), (7, 1), (2, 3)], .all, none⟩,
   ⟨[(41, 1), (7, 2), (2, 2)], .all, none⟩,
   ⟨[(101, 1), (5, 1), (2, 4)], .all, none⟩,
   ⟨[(17, 2), (7, 1), (2, 2)], .all, none⟩,
   ⟨[(37, 1), (11, 1), (5, 1), (2, 2)], .all, none⟩,
   ⟨[(73, 1), (7, 1), (2, 4)], .all, none⟩,
   ⟨[(79, 1), (13, 1), (2, 3)], .all, none⟩,
   ⟨[(103, 1), (5, 1), (2, 4)], .all, none⟩,
   ⟨[(37, 1), (7, 1), (2, 5)], .all, none⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem range9Tail6_valid : range9Tail6.all (validBase 63000001 100000000 3385) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def range9Tail7 : List Base :=
  [⟨[(13, 1), (5, 1), (2, 7)], .all, none⟩,
   ⟨[(31, 1), (17, 1), (2, 4)], .all, none⟩,
   ⟨[(53, 1), (5, 1), (2, 5)], .all, none⟩,
   ⟨[(19, 1), (7, 1), (2, 6)], .all, none⟩,
   ⟨[(41, 1), (13, 1), (2, 4)], .all, none⟩,
   ⟨[(89, 1), (3, 1), (2, 5)], .all, none⟩,
   ⟨[(83, 1), (13, 1), (2, 3)], .all, none⟩,
   ⟨[(29, 1), (19, 1), (2, 4)], .all, none⟩,
   ⟨[(43, 1), (13, 1), (2, 4)], .all, none⟩,
   ⟨[(71, 1), (2, 7)], .all, none⟩,
   ⟨[(13, 1), (11, 1), (2, 6)], .all, none⟩,
   ⟨[(17, 2), (2, 5)], .all, none⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem range9Tail7_valid : range9Tail7.all (validBase 63000001 100000000 3385) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def range9Tail8 : List Base :=
  [⟨[(53, 1), (11, 1), (2, 4)], .all, none⟩,
   ⟨[(73, 1), (2, 7)], .all, none⟩,
   ⟨[(107, 1), (11, 1), (2, 3)], .all, none⟩,
   ⟨[(31, 1), (19, 1), (2, 4)], .all, none⟩,
   ⟨[(37, 1), (2, 8)], .all, none⟩,
   ⟨[(109, 1), (11, 1), (2, 3)], .all, none⟩,
   ⟨[(19, 1), (2, 9)], .all, none⟩,
   ⟨[(113, 1), (11, 1), (2, 3)], .all, none⟩,
   ⟨[(37, 1), (17, 1), (2, 4)], .all, none⟩,
   ⟨[(79, 1), (2, 7)], .all, none⟩,
   ⟨[(29, 1), (11, 1), (2, 5)], .all, none⟩,
   ⟨[(59, 1), (11, 1), (2, 4)], .all, none⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem range9Tail8_valid : range9Tail8.all (validBase 63000001 100000000 3385) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def range9Tail9 : List Base :=
  [⟨[(83, 1), (2, 7)], .all, none⟩,
   ⟨[(127, 1), (11, 1), (2, 3)], .all, none⟩,
   ⟨[(11, 1), (2, 10)], .all, none⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem range9Tail9_valid : range9Tail9.all (validBase 63000001 100000000 3385) = true := by
  decide +kernel

private def range9Tail : List Base := range9Tail1 ++ range9Tail2 ++ range9Tail3 ++ range9Tail4 ++ range9Tail5 ++ range9Tail6 ++ range9Tail7 ++ range9Tail8 ++ range9Tail9

private theorem range9Tail_valid : range9Tail.all (validBase 63000001 100000000 3385) = true := by
  simp [range9Tail, range9Tail1_valid, range9Tail2_valid, range9Tail3_valid, range9Tail4_valid, range9Tail5_valid, range9Tail6_valid, range9Tail7_valid, range9Tail8_valid, range9Tail9_valid]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def range9Sparse1 : List SparseBlock :=
  [(0, [12563129607]),
   (16384, [14823858911]),
   (98304, [13383248920]),
   (114688, [14413816293]),
   (147456, [16997562070]),
   (229376, [7814158937]),
   (278528, [13636900487]),
   (294912, [7695745096]),
   (311296, [4467266962]),
   (327680, [1323353886]),
   (360448, [9453195936]),
   (376832, [6565234251, 10109653695]),
   (425984, [8322795980]),
   (442368, [16094822852]),
   (475136, [352398321]),
   (524288, [10411557692]),
   (540672, [9686850221]),
   (557056, [2239950985]),
   (589824, [16802660970]),
   (606208, [13736384713]),
   (638976, [825476600]),
   (671744, [8505176835]),
   (688128, [4848826657]),
   (720896, [7262623613, 12452981945]),
   (737280, [4905383310]),
   (835584, [2193817874]),
   (851968, [13692344694]),
   (868352, [11619387148]),
   (884736, [4572083473, 5150891041, 16071583803]),
   (901120, [6554696504]),
   (917504, [10273141623]),
   (933888, [9148943495, 16413374084]),
   (950272, [7755280393]),
   (983040, [2388902254]),
   (1015808, [16997476406]),
   (1032192, [8765330651]),
   (1114112, [8184187079]),
   (1146880, [3435333657, 9569421870]),
   (1179648, [3782425424]),
   (1277952, [12112381691, 12691052944]),
   (1294336, [1368746140, 16402071701]),
   (1310720, [16345373609]),
   (1327104, [1973760341]),
   (1359872, [1569019377]),
   (1376256, [10045762754]),
   (1425408, [8011239682]),
   (1458176, [3399731157, 13280568623]),
   (1507328, [15781368902]),
   (1556480, [3195195984, 12486482777, 13104238639]),
   (1572864, [6556977716]),
   (1605632, [13428376653]),
   (1622016, [577049357]),
   (1638400, [3312588976, 4906290288]),
   (1671168, [2086950110, 3688985038]),
   (1687552, [10780763743]),
   (1769472, [11003767309]),
   (1818624, [1917007506]),
   (1884160, [12444896345]),
   (1900544, [17086777931]),
   (1933312, [8893169716]),
   (1966080, [6349233291]),
   (1998848, [3009557742, 3991018109, 10716726265, 15828589840]),
   (2015232, [3349291413]),
   (2064384, [202560655, 4811077826]),
   (2129920, [2753700566]),
   (2162688, [1990357781, 12492839221]),
   (2228224, [1268040095, 3227727821]),
   (2375680, [3395539385]),
   (2392064, [5412864966]),
   (2408448, [12801212930]),
   (2424832, [9517018313, 14146536240, 14511485344]),
   (2457600, [13711221585]),
   (2473984, [11533428560]),
   (2555904, [4509055762, 10646466612]),
   (2621440, [15532604711]),
   (2637824, [5177017676]),
   (2654208, [2002919694, 3568550835, 17013390511]),
   (2686976, [2861690015]),
   (2768896, [8176112215]),
   (2834432, [4604597744]),
   (2867200, [15184676876, 16941859303]),
   (2883584, [6524379742]),
   (2916352, [10479608966, 12145761019]),
   (2949120, [2074385510]),
   (2965504, [10714616710]),
   (2998272, [32702843])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem range9Sparse1_valid :
    range9Sparse1.all (sparseValid 63000001 0 range9Tail) = true := by
  decide +kernel

private def range9Extra1 : List Exception := []

private theorem range9Extra1_valid : range9Extra1.all (validException 63000001) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem range9Covered1 :
    Covered 63000001 0 3000000 3385 range9Dense range9Sparse1 range9Extra1 := by
  unfold Covered
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def range9Sparse2 : List SparseBlock :=
  [(0, [11951918062]),
   (32768, [16778402959]),
   (65536, [4668417570]),
   (114688, [7584577135]),
   (131072, [4038349091, 8735876536]),
   (196608, [7607615651]),
   (229376, [6284221183]),
   (262144, [16213382638]),
   (327680, [4296120239]),
   (360448, [6426826796, 7297058075]),
   (393216, [8198940275, 13715384682]),
   (409600, [1500864683, 2545124360]),
   (458752, [1715611817]),
   (491520, [7978719644, 15729974380]),
   (507904, [16848750706]),
   (524288, [9288528533]),
   (540672, [5430907400]),
   (557056, [9937603524]),
   (622592, [3525450789]),
   (671744, [3962816643]),
   (704512, [10566685876]),
   (720896, [2811336863]),
   (835584, [7522783725]),
   (851968, [7364394075]),
   (868352, [1987236272]),
   (933888, [13546763792]),
   (966656, [5809443090, 11835337387]),
   (1048576, [3186760315]),
   (1097728, [1057223274, 11670930453]),
   (1130496, [13952403125]),
   (1146880, [9622993180]),
   (1196032, [15304091272]),
   (1228800, [4700923664]),
   (1245184, [1325552282]),
   (1261568, [9043104161]),
   (1277952, [1165194219, 1637090319, 1907518136, 2867207309]),
   (1327104, [2609069361]),
   (1343488, [4155848371]),
   (1376256, [7022666092]),
   (1392640, [7005835519]),
   (1409024, [14246129717]),
   (1441792, [2790375575]),
   (1474560, [4971598327]),
   (1490944, [16339194093]),
   (1507328, [16979750132]),
   (1540096, [7342428213]),
   (1556480, [14807039204]),
   (1572864, [7541652721, 9104835507]),
   (1605632, [17124594632]),
   (1622016, [10155757988]),
   (1638400, [10261705813]),
   (1671168, [8913012089, 15928115342]),
   (1720320, [14592094658]),
   (1736704, [5748435398]),
   (1769472, [1102170456, 14543873437]),
   (1802240, [16979937423]),
   (1851392, [16237303572]),
   (1900544, [475174148]),
   (1916928, [5808247491]),
   (2015232, [13321250490]),
   (2064384, [7129514112]),
   (2080768, [16457447784]),
   (2113536, [9727991908]),
   (2146304, [9467834628]),
   (2179072, [11318642438]),
   (2195456, [14879433181]),
   (2228224, [4303658154]),
   (2244608, [5903641581, 12984775680]),
   (2310144, [3994195660]),
   (2359296, [3832661179]),
   (2424832, [1362442520, 2529303609, 12246562043]),
   (2441216, [9348340072]),
   (2457600, [11017581131]),
   (2490368, [1452576863]),
   (2523136, [12771957810]),
   (2572288, [5640559896, 5699055923, 6039943482, 8015591778]),
   (2588672, [7234373304, 8741172058]),
   (2605056, [11174921615]),
   (2621440, [5385819930, 9685927620]),
   (2654208, [10375971280, 10879259392]),
   (2670592, [12771761417]),
   (2703360, [1930471191, 3521450494]),
   (2719744, [374587908]),
   (2867200, [350250205]),
   (2883584, [3852586101]),
   (2899968, [8478837742]),
   (2916352, [10806764630]),
   (2949120, [17041508706]),
   (2965504, [7669564997]),
   (2981888, [13966260768])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem range9Sparse2_valid :
    range9Sparse2.all (sparseValid 63000001 3000000 range9Tail) = true := by
  decide +kernel

private def range9Extra2 : List Exception := []

private theorem range9Extra2_valid : range9Extra2.all (validException 63000001) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem range9Covered2 :
    Covered 63000001 3000000 3000000 3385 range9Dense range9Sparse2 range9Extra2 := by
  unfold Covered
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def range9Sparse3 : List SparseBlock :=
  [(0, [5685588445]),
   (16384, [16417867484]),
   (32768, [12056859317, 13589863553]),
   (98304, [14411877498]),
   (114688, [5678324187]),
   (147456, [11335303446]),
   (196608, [15773977155]),
   (344064, [4439816981]),
   (376832, [1704166303]),
   (409600, [10204847209]),
   (458752, [1516589742, 2552403621, 13010944641]),
   (507904, [14473679475, 16203875271]),
   (573440, [16254018487]),
   (589824, [3247685916]),
   (671744, [11444340950]),
   (688128, [16196329997]),
   (704512, [1211374552, 7678859507]),
   (770048, [52626742, 11490537501]),
   (819200, [8316577283]),
   (868352, [1581389842]),
   (884736, [1328772376, 10215548542]),
   (933888, [1712550156, 15575650381]),
   (950272, [6125083663, 16122088443]),
   (1064960, [16942028359]),
   (1097728, [14298409042, 16203762215]),
   (1130496, [10284610145]),
   (1212416, [14909840040]),
   (1261568, [5253535862, 11548108420, 17027089277]),
   (1310720, [4774391935]),
   (1425408, [15355558002]),
   (1458176, [351604955]),
   (1474560, [11049120791]),
   (1490944, [3136500123, 5281919540]),
   (1523712, [13348584678]),
   (1540096, [6150231103]),
   (1622016, [2959250893]),
   (1654784, [2478014931, 6353621683, 8838605799, 12283163941]),
   (1703936, [16960831776]),
   (1736704, [1991404827]),
   (1769472, [12552648163]),
   (1785856, [1947488415, 5001991254]),
   (1802240, [6083140604]),
   (1835008, [10956676111]),
   (1867776, [463815573, 1678074490, 8415996453]),
   (1884160, [10906522255]),
   (1933312, [4986172824, 10830967068, 11055162715]),
   (2015232, [7173632668]),
   (2031616, [1977633022, 15037662156]),
   (2064384, [328309855, 6302118542]),
   (2080768, [8035380512, 16537229928]),
   (2146304, [9829497021, 10169378565]),
   (2162688, [14360258320]),
   (2228224, [2020732988]),
   (2244608, [12553689938]),
   (2260992, [4480742559]),
   (2310144, [6912497025]),
   (2326528, [8009381486]),
   (2359296, [9237010620]),
   (2375680, [14225229661, 17021781020]),
   (2392064, [3465648575]),
   (2408448, [14256442450]),
   (2424832, [8037546063]),
   (2473984, [1897116012, 4272249269]),
   (2490368, [12670060323]),
   (2506752, [2857495367, 6154209831]),
   (2539520, [9408093369]),
   (2572288, [7804747832, 15597707891]),
   (2588672, [4429375081]),
   (2703360, [9507632336]),
   (2736128, [3305247393]),
   (2768896, [6629260150]),
   (2867200, [31635206]),
   (2899968, [14226166651]),
   (2916352, [8052053499, 15738303628]),
   (2949120, [8454810171])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem range9Sparse3_valid :
    range9Sparse3.all (sparseValid 63000001 6000000 range9Tail) = true := by
  decide +kernel

private def range9Extra3 : List Exception := []

private theorem range9Extra3_valid : range9Extra3.all (validException 63000001) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem range9Covered3 :
    Covered 63000001 6000000 3000000 3385 range9Dense range9Sparse3 range9Extra3 := by
  unfold Covered
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def range9Sparse4 : List SparseBlock :=
  [(0, [202622188, 14503198896]),
   (16384, [6493116122]),
   (32768, [13907403808]),
   (81920, [12030370799]),
   (180224, [61982339, 16805565752]),
   (245760, [1969273662, 3180403548]),
   (278528, [13560396626]),
   (294912, [5116355664]),
   (311296, [7340206294]),
   (376832, [15539202456]),
   (409600, [7074867304]),
   (425984, [9030648745]),
   (475136, [4799477324]),
   (507904, [10038249316]),
   (540672, [948997060, 16400918172]),
   (557056, [100939090, 6156375168]),
   (638976, [11656076473]),
   (688128, [5902620871]),
   (720896, [15164899902]),
   (753664, [14426358302]),
   (819200, [2666828123]),
   (835584, [6383961546]),
   (884736, [7929472134, 14194689583]),
   (901120, [10812092656]),
   (917504, [993341539]),
   (950272, [6668994769]),
   (966656, [5280754898, 14815507460]),
   (983040, [2949819539]),
   (1015808, [16088349259]),
   (1064960, [13903206792, 15139537653]),
   (1130496, [2838740056]),
   (1146880, [8757899601, 9469773003]),
   (1163264, [14928721351]),
   (1212416, [3640704209, 5371993080]),
   (1228800, [15380795810]),
   (1277952, [6012652093, 16730304859]),
   (1310720, [7080261386, 7514342526]),
   (1343488, [843104553, 3422738106]),
   (1359872, [5488489526]),
   (1392640, [4291004610]),
   (1409024, [13293132599]),
   (1458176, [13112490716]),
   (1490944, [1088630941, 13262621041]),
   (1523712, [16846664214]),
   (1540096, [14776724702]),
   (1572864, [12848478087]),
   (1605632, [9058992827]),
   (1638400, [7679021544, 14533468738]),
   (1687552, [8971960994]),
   (1703936, [6249798081]),
   (1720320, [2083788184]),
   (1736704, [15638644374]),
   (1753088, [10622388918]),
   (1769472, [13191295273]),
   (1835008, [3312721131, 14547034988]),
   (1884160, [9522263996, 13658909757, 16119898439]),
   (1900544, [11704539814]),
   (1949696, [7419934249]),
   (1982464, [9182714148]),
   (1998848, [6800260055, 14044836342]),
   (2048000, [1811075579]),
   (2064384, [6005254299]),
   (2097152, [6768768683, 9577839069, 11157059233, 12972051704]),
   (2129920, [9894504473]),
   (2179072, [1907533123]),
   (2195456, [8820802649, 12632442075]),
   (2211840, [3128253067]),
   (2277376, [15901986983]),
   (2310144, [2624778987]),
   (2359296, [7302388082, 9318994283]),
   (2408448, [1067733573, 4030938322, 11407668667]),
   (2539520, [8483117574]),
   (2555904, [5622748229, 7824806702]),
   (2572288, [16924265433]),
   (2621440, [8072179894, 11529269376]),
   (2736128, [14648998277]),
   (2818048, [15634568125]),
   (2850816, [5279696424, 14069076415, 17004897567]),
   (2899968, [11325847383]),
   (2916352, [14838701360]),
   (2932736, [15359646858]),
   (2949120, [12716205979]),
   (2965504, [15379661235]),
   (2981888, [4812064372, 10469049937])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem range9Sparse4_valid :
    range9Sparse4.all (sparseValid 63000001 9000000 range9Tail) = true := by
  decide +kernel

private def range9Extra4 : List Exception := []

private theorem range9Extra4_valid : range9Extra4.all (validException 63000001) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem range9Covered4 :
    Covered 63000001 9000000 3000000 3385 range9Dense range9Sparse4 range9Extra4 := by
  unfold Covered
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def range9Sparse5 : List SparseBlock :=
  [(0, [284545883, 8343730660]),
   (16384, [9110221922, 12297008320, 13442038040, 14042774817]),
   (49152, [6746728833, 11066769482]),
   (98304, [7279225630, 11461129406]),
   (131072, [11776803259]),
   (163840, [1649632708, 14089831367]),
   (229376, [14749482294]),
   (245760, [6139419147, 14723404063]),
   (327680, [2323870762]),
   (344064, [5858538435]),
   (360448, [3517028966]),
   (376832, [6605178136]),
   (557056, [383965693]),
   (573440, [4161061953]),
   (622592, [5226174745, 8015504362, 11371057689]),
   (638976, [8629926894]),
   (655360, [10812203211]),
   (671744, [1732610121]),
   (704512, [6194076579]),
   (737280, [3320100029]),
   (753664, [10654758615]),
   (786432, [2432882042]),
   (819200, [2828064892]),
   (917504, [3001194653]),
   (966656, [13591886806]),
   (983040, [14534654148]),
   (999424, [2576716524]),
   (1048576, [11466533424]),
   (1064960, [1159871269]),
   (1081344, [8230553759, 14562913370]),
   (1097728, [15393278154]),
   (1163264, [12875606992, 15806505438]),
   (1245184, [3092493316]),
   (1261568, [14312198511]),
   (1277952, [3363968017]),
   (1343488, [8562776781, 10475392094, 16005674817]),
   (1376256, [10454499861]),
   (1409024, [4951516726]),
   (1474560, [5371898091]),
   (1490944, [7534156812]),
   (1523712, [16249033617]),
   (1540096, [15877706253]),
   (1638400, [11349995985]),
   (1654784, [3298871061]),
   (1687552, [1651611952, 10497541288]),
   (1720320, [10162050472]),
   (1736704, [6854783932, 6867241191, 12597680445]),
   (1753088, [14840767012]),
   (1785856, [3394523940]),
   (1802240, [14702417975]),
   (1835008, [3086293819, 13525599160]),
   (1851392, [10018439397]),
   (1884160, [3608267036]),
   (1900544, [10405249091]),
   (1933312, [4734555939]),
   (1982464, [6087121927]),
   (2015232, [5713975788, 14433833252]),
   (2080768, [7188322672]),
   (2162688, [6446958674]),
   (2195456, [1505985369]),
   (2211840, [6827396091, 8101673933]),
   (2228224, [11526280673]),
   (2244608, [2789330146]),
   (2260992, [15707773202]),
   (2293760, [16448296269]),
   (2342912, [16577053999]),
   (2359296, [7062207147]),
   (2375680, [14623451493]),
   (2424832, [2979383935, 5709801796]),
   (2473984, [6357727136, 16826886432]),
   (2506752, [10070856425]),
   (2523136, [2711828774, 11419335349]),
   (2588672, [7737727048]),
   (2621440, [4778463284, 8391817683]),
   (2686976, [16693577313]),
   (2703360, [5685645534]),
   (2736128, [16680865058]),
   (2752512, [12917650171]),
   (2834432, [6086152530, 8388818433, 13116965287]),
   (2867200, [14986432649]),
   (2883584, [5268244073]),
   (2899968, [5526008237, 11432946827]),
   (2949120, [275958640, 10578048266]),
   (2965504, [4744104258])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem range9Sparse5_valid :
    range9Sparse5.all (sparseValid 63000001 12000000 range9Tail) = true := by
  decide +kernel

private def range9Extra5 : List Exception := []

private theorem range9Extra5_valid : range9Extra5.all (validException 63000001) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem range9Covered5 :
    Covered 63000001 12000000 3000000 3385 range9Dense range9Sparse5 range9Extra5 := by
  unfold Covered
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def range9Sparse6 : List SparseBlock :=
  [(0, [7857121668]),
   (16384, [11468407295]),
   (114688, [1777452176]),
   (147456, [17060668573]),
   (163840, [11566988459]),
   (212992, [5649776793]),
   (229376, [10697814805]),
   (262144, [2211799460]),
   (294912, [5058409514]),
   (327680, [4494312670]),
   (344064, [3813919460]),
   (425984, [16131337009]),
   (442368, [16167228709, 16764979241]),
   (573440, [15071322295]),
   (589824, [10802494589, 12828378086]),
   (688128, [6427888102, 16966261810]),
   (737280, [9957589386]),
   (786432, [8214761894]),
   (950272, [163926617]),
   (966656, [13764986576]),
   (983040, [13210312734]),
   (1015808, [15686968474, 16051901209]),
   (1032192, [9957423473]),
   (1081344, [3889417268, 10571885142]),
   (1097728, [9256868625, 11912976140]),
   (1114112, [14626743975]),
   (1130496, [1816249602]),
   (1245184, [13492244643]),
   (1359872, [2276704979, 6186807353]),
   (1441792, [13356886854]),
   (1490944, [7710283740]),
   (1523712, [14896318749]),
   (1605632, [11769264553]),
   (1638400, [5338654888]),
   (1654784, [5435960122]),
   (1671168, [4984123692]),
   (1703936, [13788833662]),
   (1720320, [5075313081]),
   (1802240, [6717318477, 15520273612]),
   (1818624, [7516378490]),
   (1835008, [6747919107]),
   (1851392, [17105524764]),
   (1884160, [1773189731]),
   (1900544, [13447272394]),
   (1966080, [12087202379]),
   (1982464, [7414618555]),
   (1998848, [12163598209]),
   (2211840, [5506421443, 7577151189]),
   (2260992, [16217608838]),
   (2293760, [14906702481]),
   (2310144, [13892909103]),
   (2342912, [1804943455]),
   (2359296, [7890877431]),
   (2375680, [10686154843]),
   (2408448, [6615486591]),
   (2441216, [11028018743]),
   (2457600, [14009152441]),
   (2490368, [14431920195]),
   (2523136, [6050425013]),
   (2572288, [1261684664]),
   (2605056, [6550788619]),
   (2621440, [5035280278, 10011843865]),
   (2637824, [15557949207]),
   (2670592, [10160885877, 15659592182]),
   (2719744, [13363419114]),
   (2801664, [15022038030]),
   (2834432, [1515378692]),
   (2916352, [3381888028, 15291568331]),
   (2949120, [6273909627])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem range9Sparse6_valid :
    range9Sparse6.all (sparseValid 63000001 15000000 range9Tail) = true := by
  decide +kernel

private def range9Extra6 : List Exception := []

private theorem range9Extra6_valid : range9Extra6.all (validException 63000001) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem range9Covered6 :
    Covered 63000001 15000000 3000000 3385 range9Dense range9Sparse6 range9Extra6 := by
  unfold Covered
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def range9Sparse7 : List SparseBlock :=
  [(0, [6355751092]),
   (16384, [2686750902]),
   (32768, [13724128961]),
   (49152, [801194530, 2568312108, 3917596970]),
   (81920, [1020342319]),
   (98304, [2457979377, 7900168485]),
   (114688, [8383610952, 12570661554]),
   (131072, [2261076473]),
   (147456, [3578093785, 4226003517]),
   (163840, [12910172209, 13470306910]),
   (180224, [743513252, 3302246356, 13576282200]),
   (196608, [6006490273, 7956944169, 9498315749]),
   (262144, [208837104, 4681145626, 11274446874]),
   (294912, [11486327878]),
   (311296, [3591381855]),
   (360448, [8404409243]),
   (376832, [3078972138]),
   (409600, [8474857654]),
   (458752, [361810364, 7669633733]),
   (491520, [15786516856]),
   (507904, [3459315624]),
   (540672, [1363416297]),
   (589824, [10294223676, 16402926632]),
   (688128, [5641622441]),
   (737280, [15831540582]),
   (753664, [6295814645]),
   (770048, [974312431, 13283659833]),
   (786432, [7396881310]),
   (802816, [4797547739]),
   (835584, [4317103239]),
   (901120, [7225979304, 16512138360]),
   (950272, [13369537414, 16719755903]),
   (1015808, [12556923120, 16941980308]),
   (1032192, [16661123567]),
   (1097728, [2199048428, 8534569427]),
   (1146880, [13424966000]),
   (1163264, [11135156328]),
   (1196032, [13536351732]),
   (1245184, [5800920522]),
   (1327104, [7863390976]),
   (1409024, [2415100096]),
   (1490944, [434255646]),
   (1523712, [240491303, 451012382, 5855597850]),
   (1556480, [3236132638]),
   (1605632, [3016096825, 6680623683]),
   (1654784, [4356031285]),
   (1687552, [4970434802]),
   (1720320, [234074752, 2533638657]),
   (1736704, [3493934602]),
   (1753088, [4299485810]),
   (1769472, [6538997922]),
   (1818624, [16535141372]),
   (1835008, [202545996]),
   (1851392, [7114690607]),
   (1867776, [15500398717]),
   (1900544, [3129274737]),
   (1933312, [5656371557]),
   (1982464, [14976997800]),
   (2031616, [15033676044]),
   (2048000, [11572431490]),
   (2080768, [2321734061]),
   (2113536, [1386358470]),
   (2129920, [16411408739]),
   (2146304, [6167950182]),
   (2162688, [629155761]),
   (2179072, [4177752353]),
   (2195456, [6712167119]),
   (2228224, [5470720015]),
   (2277376, [16562542339]),
   (2293760, [16122944514, 17074234515]),
   (2310144, [15605081609]),
   (2326528, [11422386900]),
   (2375680, [2341610780]),
   (2392064, [2893353035]),
   (2408448, [8567112053]),
   (2424832, [14911025234, 16276122742]),
   (2457600, [12036782792]),
   (2506752, [14097397842, 16299395690]),
   (2605056, [9642809593]),
   (2621440, [8811526424, 16424088096]),
   (2654208, [11894060923]),
   (2686976, [12142680089]),
   (2768896, [9097677074]),
   (2785280, [7264592122]),
   (2818048, [6326320236, 9799191343]),
   (2834432, [1395981411]),
   (2850816, [15000274060]),
   (2916352, [8421356539]),
   (2981888, [1109538870])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem range9Sparse7_valid :
    range9Sparse7.all (sparseValid 63000001 18000000 range9Tail) = true := by
  decide +kernel

private def range9Extra7 : List Exception := []

private theorem range9Extra7_valid : range9Extra7.all (validException 63000001) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem range9Covered7 :
    Covered 63000001 18000000 3000000 3385 range9Dense range9Sparse7 range9Extra7 := by
  unfold Covered
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def range9Sparse8 : List SparseBlock :=
  [(16384, [2614206711, 5546271039]),
   (32768, [9128080111]),
   (49152, [492007895, 14518727918]),
   (81920, [13585496377]),
   (147456, [134242778]),
   (180224, [6526702289]),
   (245760, [11782048498]),
   (262144, [4624324390]),
   (294912, [7308626694]),
   (393216, [6752037387]),
   (409600, [12435167779]),
   (491520, [1964243103]),
   (524288, [12534726678]),
   (573440, [9464746998]),
   (589824, [9498296662]),
   (622592, [8211471395, 12377589666, 14708480296]),
   (671744, [5007088208]),
   (704512, [4206121747]),
   (720896, [4176655395]),
   (770048, [15985789780]),
   (819200, [15973185135]),
   (868352, [3003404970, 16928271361]),
   (884736, [11822993715]),
   (917504, [10118896278]),
   (1015808, [11382339731]),
   (1032192, [7896942819, 12987844438]),
   (1048576, [8066007737]),
   (1081344, [13452535476]),
   (1146880, [7930625043]),
   (1179648, [13185024157]),
   (1196032, [1444067575]),
   (1228800, [15221201386]),
   (1294336, [6521232360]),
   (1327104, [12829536360]),
   (1392640, [8698063728]),
   (1409024, [16126088795]),
   (1425408, [1772413013]),
   (1441792, [9038017320]),
   (1523712, [8334267129]),
   (1589248, [15994104460]),
   (1654784, [10385144546]),
   (1671168, [12377425129]),
   (1687552, [9913376861, 12148998341]),
   (1736704, [2372138110]),
   (1753088, [5793747204]),
   (1769472, [12301129571]),
   (1835008, [5923456463]),
   (1851392, [12566448257]),
   (1900544, [13992310482]),
   (1916928, [6773945666, 11083563894]),
   (1966080, [197273634, 12426916179, 16785644498]),
   (2048000, [16531878478]),
   (2080768, [17037409073]),
   (2146304, [9168866378]),
   (2162688, [17142236466]),
   (2228224, [3960587631]),
   (2260992, [11822819667]),
   (2293760, [4253193482]),
   (2310144, [10537280751]),
   (2326528, [6961601376, 9037888147]),
   (2359296, [9250677933]),
   (2392064, [9870456836]),
   (2473984, [5420315599]),
   (2506752, [2426603918]),
   (2539520, [7637025112, 15469954767, 15875566546]),
   (2555904, [12106003031]),
   (2637824, [9460262702]),
   (2670592, [9478320416, 9582025029]),
   (2768896, [12240165820]),
   (2785280, [10351727809]),
   (2850816, [5050153754]),
   (2932736, [9914403275]),
   (2981888, [13991449952])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem range9Sparse8_valid :
    range9Sparse8.all (sparseValid 63000001 21000000 range9Tail) = true := by
  decide +kernel

private def range9Extra8 : List Exception := []

private theorem range9Extra8_valid : range9Extra8.all (validException 63000001) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem range9Covered8 :
    Covered 63000001 21000000 3000000 3385 range9Dense range9Sparse8 range9Extra8 := by
  unfold Covered
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def range9Sparse9 : List SparseBlock :=
  [(32768, [1134661653, 10753235595]),
   (65536, [220459381, 6443639372, 14061704086]),
   (131072, [12827366972]),
   (163840, [2711860629]),
   (212992, [3366033717]),
   (245760, [5985384329, 10844477389]),
   (311296, [8003074906, 13837027897, 14640363541]),
   (344064, [14578582971]),
   (376832, [3676653733]),
   (393216, [11948639672]),
   (409600, [2932117922]),
   (442368, [6909279527]),
   (491520, [14912098439]),
   (507904, [11098430481]),
   (573440, [1649470487]),
   (589824, [8516651590, 12225693235]),
   (622592, [16194380637]),
   (638976, [2223134250, 7529060450, 7581268573]),
   (671744, [9958626236]),
   (753664, [6697555032, 15643903264]),
   (770048, [7752186156]),
   (851968, [10903447406]),
   (868352, [3359820626, 15520323855]),
   (901120, [5487361036]),
   (917504, [4519467565]),
   (983040, [14751649874]),
   (1032192, [9396368132]),
   (1130496, [8975928337]),
   (1277952, [6937726058, 10045463042]),
   (1294336, [13879056713]),
   (1327104, [10561604874, 14040569437]),
   (1359872, [3233988665, 14948671881]),
   (1409024, [2839813385]),
   (1425408, [994128633, 7648544477]),
   (1474560, [1800637335]),
   (1490944, [16251016565]),
   (1540096, [2293586899]),
   (1556480, [14642420409]),
   (1572864, [9587164363, 13889542782]),
   (1671168, [4645261798]),
   (1703936, [11175861541]),
   (1720320, [2460006846, 5883779288, 12876565073]),
   (1736704, [15936488926]),
   (1753088, [15215079902]),
   (1769472, [10014005917]),
   (1785856, [13306761669]),
   (1802240, [14371980173, 14699053462]),
   (1835008, [3343075]),
   (1851392, [3818164319, 4494395254]),
   (1900544, [14664520335]),
   (1916928, [15144826131]),
   (1949696, [2220033215]),
   (1982464, [10478525375, 16034907354]),
   (2015232, [14780901125]),
   (2031616, [10884461250]),
   (2080768, [9728736389]),
   (2097152, [6605364467]),
   (2179072, [5873424012]),
   (2211840, [10240619310]),
   (2260992, [6675244333]),
   (2293760, [10927571364]),
   (2326528, [4272024101]),
   (2342912, [9527715486, 16473322509]),
   (2375680, [85051199, 11519799942]),
   (2408448, [5569194360]),
   (2424832, [5983525493, 16571840153]),
   (2457600, [8334409826]),
   (2523136, [1444213932, 10900231027]),
   (2539520, [11975869484]),
   (2605056, [4597093210]),
   (2621440, [1362205283]),
   (2686976, [3567430101, 16825637278]),
   (2752512, [12765428797, 16786985087]),
   (2850816, [11734740048]),
   (2916352, [16625382043]),
   (2949120, [10688303596]),
   (2981888, [14296390821])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem range9Sparse9_valid :
    range9Sparse9.all (sparseValid 63000001 24000000 range9Tail) = true := by
  decide +kernel

private def range9Extra9 : List Exception := []

private theorem range9Extra9_valid : range9Extra9.all (validException 63000001) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem range9Covered9 :
    Covered 63000001 24000000 3000000 3385 range9Dense range9Sparse9 range9Extra9 := by
  unfold Covered
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def range9Sparse10 : List SparseBlock :=
  [(0, [2213626504]),
   (16384, [14417171652]),
   (163840, [14265981316, 16005601217]),
   (180224, [12365034650]),
   (278528, [7325557150]),
   (294912, [7401984227]),
   (344064, [3779339194]),
   (393216, [7672944]),
   (409600, [1588698408]),
   (491520, [4852979977]),
   (540672, [9410147741]),
   (606208, [15408005837]),
   (622592, [43234239]),
   (655360, [1277324221]),
   (688128, [12740246062]),
   (720896, [7292925747]),
   (753664, [4558462152]),
   (819200, [1364343780]),
   (835584, [10835040980]),
   (851968, [4438768892, 12942670779]),
   (933888, [3260208951, 5666609561]),
   (966656, [3098654835]),
   (999424, [13347684956, 16026483522]),
   (1032192, [8211681803]),
   (1064960, [4947400974]),
   (1097728, [9903952151]),
   (1114112, [14296584950]),
   (1146880, [12579874380]),
   (1196032, [5608979767]),
   (1245184, [7694576550]),
   (1261568, [14538838847]),
   (1294336, [7414716720]),
   (1310720, [606319269]),
   (1359872, [4434766212, 6602081329]),
   (1441792, [591675849, 5536675514]),
   (1474560, [281338553, 8449490054, 13575010134]),
   (1490944, [2809377835]),
   (1507328, [5982446188, 12420431071, 12984799744]),
   (1605632, [5737001664]),
   (1638400, [6596736707]),
   (1703936, [11603736005]),
   (1720320, [15566247924]),
   (1736704, [15118646117]),
   (1769472, [15110173949]),
   (1785856, [3812855049, 14675104915]),
   (1818624, [7774442638]),
   (1835008, [3570660964]),
   (1851392, [15363008547]),
   (1916928, [2678338093, 9277946778]),
   (1933312, [12249600854]),
   (1966080, [8101642429]),
   (1982464, [15275780705]),
   (1998848, [11943506685]),
   (2015232, [6982620099]),
   (2031616, [3633595196]),
   (2113536, [13260579053]),
   (2129920, [14096292835, 16078150084]),
   (2162688, [3539003355, 11955889286]),
   (2211840, [7938908259]),
   (2260992, [10539587448]),
   (2277376, [9984839973]),
   (2342912, [1134696454]),
   (2359296, [8768309862]),
   (2408448, [12084066233]),
   (2424832, [8735969427]),
   (2457600, [4119065649]),
   (2490368, [543441038]),
   (2506752, [12584105100]),
   (2539520, [9983806188]),
   (2555904, [2067909705]),
   (2588672, [794925229, 13912644722]),
   (2637824, [9397385870]),
   (2654208, [2459050620]),
   (2670592, [7094804894]),
   (2686976, [12705786595, 16360231429]),
   (2719744, [3688015468]),
   (2736128, [873581007]),
   (2768896, [16160793266]),
   (2965504, [9676525730])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem range9Sparse10_valid :
    range9Sparse10.all (sparseValid 63000001 27000000 range9Tail) = true := by
  decide +kernel

private def range9Extra10 : List Exception := []

private theorem range9Extra10_valid : range9Extra10.all (validException 63000001) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem range9Covered10 :
    Covered 63000001 27000000 3000000 3385 range9Dense range9Sparse10 range9Extra10 := by
  unfold Covered
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def range9Sparse11 : List SparseBlock :=
  [(65536, [4767933251]),
   (81920, [1181850544]),
   (212992, [7207076751]),
   (229376, [16495358104]),
   (245760, [6287343682]),
   (278528, [9543356756]),
   (311296, [14140292148]),
   (409600, [8239861829, 10473400786, 14049155790]),
   (442368, [13332992424]),
   (458752, [6285496582]),
   (475136, [8448492399, 15036742185]),
   (491520, [11017597160]),
   (507904, [2714960660, 11258676831, 14074342109]),
   (606208, [3339793532]),
   (638976, [8485377465]),
   (655360, [6184619158]),
   (737280, [1388419138, 13707263186]),
   (753664, [6430255794]),
   (770048, [9692225992, 15570409676]),
   (819200, [8071074124, 14031053207]),
   (868352, [5768602279, 16139786682]),
   (933888, [11741114516]),
   (983040, [5182168094]),
   (999424, [11736815900]),
   (1015808, [644034862, 16969145619]),
   (1032192, [5647893294]),
   (1048576, [2676013625, 15537050159]),
   (1114112, [13113649437]),
   (1146880, [2740171492]),
   (1196032, [2315391962]),
   (1245184, [11516562512]),
   (1310720, [8599720831]),
   (1327104, [12493034374]),
   (1343488, [11718182192]),
   (1359872, [4050786347]),
   (1409024, [9022087897]),
   (1490944, [16817367309]),
   (1507328, [36817459, 16168179976]),
   (1540096, [1830998518]),
   (1589248, [14090916701]),
   (1638400, [8641562223, 9899905231, 11620549045]),
   (1687552, [17175868729]),
   (1835008, [2307069809]),
   (1851392, [16624321669]),
   (1867776, [2137208718, 10718769630]),
   (1884160, [15939703884]),
   (1916928, [16882721, 7481909600]),
   (1949696, [6592697275]),
   (1966080, [15764429382]),
   (2015232, [2643606335, 3999601966, 15333503224, 17066893433, 17114108460]),
   (2031616, [6697554456]),
   (2048000, [14705367761]),
   (2080768, [7833088094, 15596666069]),
   (2097152, [294949983, 16611678614]),
   (2113536, [12163662241]),
   (2195456, [6287470969, 7948455097]),
   (2260992, [8088999397, 14094055055]),
   (2277376, [4668406066]),
   (2326528, [9305293877]),
   (2359296, [10573946002]),
   (2375680, [12076574404]),
   (2392064, [1955772103]),
   (2408448, [8177879464, 16871734165]),
   (2424832, [3257017061]),
   (2441216, [4247798232, 7785817612]),
   (2457600, [10835277287]),
   (2506752, [12254035982]),
   (2637824, [11978113691]),
   (2686976, [14016615403]),
   (2768896, [10412601670, 12777997830]),
   (2785280, [8423329071]),
   (2801664, [3490850508]),
   (2818048, [3759371852, 9563347450]),
   (2834432, [8700240332]),
   (2899968, [9624154581]),
   (2916352, [6945883546, 15822025884]),
   (2932736, [11751727563])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem range9Sparse11_valid :
    range9Sparse11.all (sparseValid 63000001 30000000 range9Tail) = true := by
  decide +kernel

private def range9Extra11 : List Exception := []

private theorem range9Extra11_valid : range9Extra11.all (validException 63000001) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem range9Covered11 :
    Covered 63000001 30000000 3000000 3385 range9Dense range9Sparse11 range9Extra11 := by
  unfold Covered
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def range9Sparse12 : List SparseBlock :=
  [(49152, [10467096382, 12206757228, 12260001538]),
   (98304, [8796837124]),
   (114688, [4196577341]),
   (147456, [15393341898]),
   (180224, [1590834407, 13041284663]),
   (278528, [12075580498]),
   (311296, [1447261842]),
   (344064, [7453510121, 10778644528]),
   (360448, [11812493516]),
   (409600, [15694221419]),
   (507904, [16052949012]),
   (540672, [6220204834, 10170186928, 14930900416]),
   (557056, [5075248337]),
   (589824, [11071059102]),
   (622592, [11525231904, 15410070250]),
   (671744, [16228980836]),
   (737280, [11986572587]),
   (753664, [7433473132]),
   (819200, [1361384773, 15598900457, 16086350580]),
   (851968, [13007937703]),
   (933888, [5650881076, 10485877201]),
   (950272, [6911407232, 13394656238]),
   (966656, [16454553890]),
   (983040, [177347807, 13041175252]),
   (999424, [2749665693, 16015112511]),
   (1048576, [6502349, 2254485318, 5457953703, 13533107413]),
   (1064960, [3912352787]),
   (1081344, [2423435312]),
   (1097728, [12897819394, 14483037193]),
   (1179648, [7686179270]),
   (1212416, [851561609, 11361438179]),
   (1228800, [5438090549]),
   (1261568, [2141369173]),
   (1277952, [12609337183]),
   (1310720, [3934468625]),
   (1327104, [3401926297, 13518500738, 14522063647]),
   (1392640, [7862412101]),
   (1474560, [778312974]),
   (1490944, [10561427505, 12926022320]),
   (1507328, [12293540969]),
   (1523712, [7271176142]),
   (1540096, [12149032374]),
   (1556480, [6250736196]),
   (1572864, [1593100096, 2319794226, 13886522131]),
   (1589248, [8481181841]),
   (1622016, [7838216315, 15704639071]),
   (1638400, [4095853958, 6114257547, 7122112529]),
   (1654784, [5843907047, 11122363675]),
   (1671168, [12483576335]),
   (1687552, [9861962087, 15121660343]),
   (1703936, [7718677199]),
   (1720320, [14830359680]),
   (1736704, [3133355586]),
   (1769472, [5519865002]),
   (1818624, [1145117769]),
   (1835008, [9657669285]),
   (1867776, [2193739049, 4116021463, 12458360959]),
   (1900544, [2553333592]),
   (1916928, [3489778986]),
   (1949696, [5575044, 6627345786]),
   (1982464, [12035785806]),
   (2031616, [626114711, 5358391917]),
   (2048000, [813809786, 11820839420]),
   (2064384, [429222351]),
   (2129920, [13658948022, 13919951688]),
   (2146304, [2333185964]),
   (2195456, [5306137833, 6600845419]),
   (2211840, [1140033275, 1275429690]),
   (2244608, [4077950543, 14882559380]),
   (2310144, [17054286225]),
   (2342912, [2783265693, 3409064899]),
   (2359296, [12090434773]),
   (2392064, [8112973276]),
   (2408448, [4638201328, 13461866382]),
   (2441216, [8942382058]),
   (2523136, [717330937]),
   (2588672, [9398563619]),
   (2605056, [6302241414, 15080679709]),
   (2670592, [1076171685, 3189873637]),
   (2703360, [4358027129, 7705133114, 15653189362]),
   (2719744, [3410268265, 7836134140]),
   (2736128, [10373886071]),
   (2768896, [5243981020]),
   (2818048, [12218144146]),
   (2850816, [3019957402]),
   (2899968, [11109853044]),
   (2916352, [3136437307])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem range9Sparse12_valid :
    range9Sparse12.all (sparseValid 63000001 33000000 range9Tail) = true := by
  decide +kernel

private def range9Extra12 : List Exception := []

private theorem range9Extra12_valid : range9Extra12.all (validException 63000001) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem range9Covered12 :
    Covered 63000001 33000000 3000000 3385 range9Dense range9Sparse12 range9Extra12 := by
  unfold Covered
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def range9Sparse13 : List SparseBlock :=
  [(0, [8617439957, 9896538981, 9963803061]),
   (49152, [5767352482]),
   (98304, [2225224742, 2360521800]),
   (163840, [1154826567]),
   (180224, [8343558588, 13366270859]),
   (196608, [16415790000]),
   (212992, [14797717514]),
   (245760, [2769537420, 3184709799]),
   (311296, [14299488791]),
   (327680, [3613639181]),
   (344064, [1954894954]),
   (376832, [14649795427]),
   (393216, [9573811974, 14163358659]),
   (425984, [12453064770]),
   (507904, [9984865861]),
   (524288, [7847775042, 8602784546]),
   (557056, [1296225353, 5479984133, 11686650775]),
   (622592, [5573412888]),
   (671744, [496205951]),
   (704512, [15901841927]),
   (753664, [4706220266]),
   (770048, [12431168000]),
   (786432, [10602349560, 16673740775]),
   (819200, [9643964935]),
   (835584, [5713917628]),
   (868352, [5196915378, 14784237864]),
   (901120, [9377714651, 11391030043]),
   (950272, [1731309787, 5335257281]),
   (966656, [1222824253])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem range9Sparse13_valid :
    range9Sparse13.all (sparseValid 63000001 36000000 range9Tail) = true := by
  decide +kernel

private def range9Extra13 : List Exception := []

private theorem range9Extra13_valid : range9Extra13.all (validException 63000001) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem range9Covered13 :
    Covered 63000001 36000000 1000000 3385 range9Dense range9Sparse13 range9Extra13 := by
  unfold Covered
  decide +kernel

private theorem range9Represents (n : ℕ) (hlo : 63000001 ≤ n) (hhi : n ≤ 100000000) : Represents n := by
  by_cases h1 : n < 66000001
  · exact block_sound range9Dense_valid range9Tail_valid
      range9Sparse1_valid range9Extra1_valid range9Covered1 n (by omega) (by omega) hhi
  by_cases h2 : n < 69000001
  · exact block_sound range9Dense_valid range9Tail_valid
      range9Sparse2_valid range9Extra2_valid range9Covered2 n (by omega) (by omega) hhi
  by_cases h3 : n < 72000001
  · exact block_sound range9Dense_valid range9Tail_valid
      range9Sparse3_valid range9Extra3_valid range9Covered3 n (by omega) (by omega) hhi
  by_cases h4 : n < 75000001
  · exact block_sound range9Dense_valid range9Tail_valid
      range9Sparse4_valid range9Extra4_valid range9Covered4 n (by omega) (by omega) hhi
  by_cases h5 : n < 78000001
  · exact block_sound range9Dense_valid range9Tail_valid
      range9Sparse5_valid range9Extra5_valid range9Covered5 n (by omega) (by omega) hhi
  by_cases h6 : n < 81000001
  · exact block_sound range9Dense_valid range9Tail_valid
      range9Sparse6_valid range9Extra6_valid range9Covered6 n (by omega) (by omega) hhi
  by_cases h7 : n < 84000001
  · exact block_sound range9Dense_valid range9Tail_valid
      range9Sparse7_valid range9Extra7_valid range9Covered7 n (by omega) (by omega) hhi
  by_cases h8 : n < 87000001
  · exact block_sound range9Dense_valid range9Tail_valid
      range9Sparse8_valid range9Extra8_valid range9Covered8 n (by omega) (by omega) hhi
  by_cases h9 : n < 90000001
  · exact block_sound range9Dense_valid range9Tail_valid
      range9Sparse9_valid range9Extra9_valid range9Covered9 n (by omega) (by omega) hhi
  by_cases h10 : n < 93000001
  · exact block_sound range9Dense_valid range9Tail_valid
      range9Sparse10_valid range9Extra10_valid range9Covered10 n (by omega) (by omega) hhi
  by_cases h11 : n < 96000001
  · exact block_sound range9Dense_valid range9Tail_valid
      range9Sparse11_valid range9Extra11_valid range9Covered11 n (by omega) (by omega) hhi
  by_cases h12 : n < 99000001
  · exact block_sound range9Dense_valid range9Tail_valid
      range9Sparse12_valid range9Extra12_valid range9Covered12 n (by omega) (by omega) hhi
  exact block_sound range9Dense_valid range9Tail_valid
      range9Sparse13_valid range9Extra13_valid range9Covered13 n (by omega) (by omega) hhi

end OMA.PracticalCover

open OMA.PracticalCover in
theorem OMA.solution : OMA.R_oeis_a373616_R2.H1 := by
  intro n hlo hhi
  have hcap : n ≤ 100000000 := hhi
  by_cases h1 : n ≤ 2000000
  · exact range1Represents n (by omega) h1
  by_cases h2 : n ≤ 3000000
  · exact range2Represents n (by omega) h2
  by_cases h3 : n ≤ 5000000
  · exact range3Represents n (by omega) h3
  by_cases h4 : n ≤ 8000000
  · exact range4Represents n (by omega) h4
  by_cases h5 : n ≤ 13000000
  · exact range5Represents n (by omega) h5
  by_cases h6 : n ≤ 22000000
  · exact range6Represents n (by omega) h6
  by_cases h7 : n ≤ 38000000
  · exact range7Represents n (by omega) h7
  by_cases h8 : n ≤ 63000000
  · exact range8Represents n (by omega) h8
  exact range9Represents n (by omega) hcap
