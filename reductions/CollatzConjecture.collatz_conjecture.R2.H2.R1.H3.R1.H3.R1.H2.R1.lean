import OMAReductions.R_CollatzConjecture_collatz_conjecture_R2_H2_R1_H3_R1_H3_R1

-- Reduction CollatzConjecture.collatz_conjecture.R2.H2.R1.H3.R1.H3.R1.H2.R1 of step CollatzConjecture.collatz_conjecture.R2.H2.R1.H3.R1.H3.R1.H2

/-!
# Mod-2^21 Terras sieve for R2.H2.R1.H3.R1.H3.R1.H2

The 477 surviving classes modulo `2 ^ 16 = 65536` of `H2` lift to `15264` classes modulo
`2 ^ 21 = 2097152`. A kernel-checked tail-recursive Terras scan (`terrasCert 36`) coupled with
`lift_cert` eliminates `5010` classes (`32.82%`), leaving `10254` surviving classes packed as
bitmasks across four balanced hypotheses `H1`..`H4` (2552 + 2536 + 2668 + 2498 = 10254).
-/

namespace OMA.R_CollatzConjecture_collatz_conjecture_R2_H2_R1_H3_R1_H3_R1_H2_R1

open CollatzConjecture
open OMA.R_CollatzConjecture_collatz_conjecture_R2
open OMA.R_CollatzConjecture_collatz_conjecture_R2_H2_R1_H3_R1_H3_R1

def H1 : Prop := ∀ n : ℕ, 50000 ≤ n → let j := ([27,671,1007,1503,1883,2715,3327,3823,4575,4839,5659,6623,6887,7423,7839,8219,8935,9447,9883,10471,10911,11003,11775,12015,12955,13543,14055,15003,15099,15899,16367,17243,17887,18151,18687,19175,19483,20123,20959,21151,21759,22247,23039,23279,23807,24219,24603,25319,25627,26271,27103,27375,28187,28699,29339,29423,30175,31231,31483,32411,32751,33279,33519,34023,34463,35483,36095,36591,37403,37615,38559,39167,39591,39999,40603,40987,41703,42463,43239,43675,43759,44263,44703,45567,46107,46751,47583,47847,48383,49179,49895,50203,50919,51679,51943,52455,52903,53727,53927,54527,55015,55775,56047,56831,57083,58011,58395,59039,59455,60135,60647,61087,61275,61951,62191,63003,63967,64239,64991,65519] : List ℕ).idxOf (n % 65536); j < 120 → Nat.testBit 0xa8ba98b175316351d45d4c58a98b1a8b98b1a8ba7bffbbebfddf5bdf3517531658d45d4c45d4c58dfff7ffffb1a8ba98eb7bffbbb7bffbbe17531635bffbbeb77fffffffdeffeefafddf5bdffbbeb7bfbffbbeb77bffbbebadeffeef4c58d45d98b1a8bab7bffbbeadeffeefd4c58d45adeffeef8d45d4c5b1a8ba98bffbbeb7b7bffbbe63517531ffdfffffba98b1a858d45d4c8ba98b1a98b1a8baadeffeefd45d4c58eefadefff5bdffddadeffeeff5bdffdd4c58d45d4c58d45dd45d4c58f7ff77d68ba98b1aadeffeefc6a2ea627531635177d6f7ffd45d4c58efadeffedeffeefa635175317ff77d6fffbbeb7b1a8ba98ba8ba98b17ff77d6f45d4c58dffffdfffd45d4c58df5bdffdea62c6a22ea62c6affffffef31635175fffffdfffadeffeedf5bdffd1a8ba98bffffbffffffff7ffdffddf5b1753163535175316a62c6a2ec58d45d41a8ba98bffffff7f16351753c6a2ea62df5bdffd77d6f7ff517531638b1a8ba9eb7bffbb53163517fddf5bdfdf5bdffdffff7ffffddf5bdffffffeff7bffbbeb531635178d45d4c55d4c58d42c6a2ea658d45d4cffffff7fffffffeffbbeb7bffddf5bdfffffff7fa8ba98b18ba98b1a4c58d45dbdffddf577d6f7ffea62c6a2ffddf5bd6a2ea62c35175316efadeffeff77d6f7f77d6f7f (j * 32 + n / 65536 % 32) = true → n % 3 ≠ 2 → ∃ m : ℕ, let e := ((Finset.range m).filter (fun i => collatzStep^[i] n % 2 = 0)).card; let o := ((Finset.range m).filter (fun i => collatzStep^[i] n % 2 = 1)).card; 3001 ^ o < 2 ^ e * 1000 ^ o

def H2 : Prop := ∀ n : ℕ, 50000 ≤ n → let j := ([63,743,1051,1691,2111,2811,3583,3931,4607,4847,5791,6655,6895,7647,7919,8255,8943,9471,9887,10495,10919,11291,11803,12123,12959,13791,14591,15015,15387,16031,16447,17435,17919,18267,18911,19183,19711,20135,20991,21159,21983,22591,23195,23291,24031,24223,25055,25327,25855,26687,27135,27387,28315,29151,29343,29723,30367,31387,31807,32415,32795,33435,33627,34047,34879,35559,36351,36699,37531,37915,38631,39391,39655,40191,40607,41439,41711,42495,43263,43679,43771,44287,44775,45723,46311,46823,47615,47855,48639,49663,49903,50431,50927,51711,51963,52479,52975,53759,53999,54783,55323,55807,56303,56859,57371,58087,58623,59111,59871,60155,60671,61095,61467,62107,62491,63135,63999,64495,65023] : List ℕ).idxOf (n % 65536); j < 119 → Nat.testBit 0xfffffffd98b1a8bafffdffffbfffffffb7bffbbeffeefaded4c58d454c58d45d2c6a2ea6eb7bffbbffffffffd4c58d452c6a2ea6a62c6a2ed4c58d45effeefad98b1a8baffff7fffb1a8ba985d4c58d4deffeefaea62c6a21a8ba98b7d6f7ff72ea62c6afdffffff75316351bffbbeb7a98b1a8bff77d6f7feffffffa98b1a8bfffffeffd4c58d45effeefadff7fffffb1a8ba9845d4c58dbeb7bffbeffeefadf7ff77d65d4c58d4fddf5bdf2ea62c6a8ba98b1aff7fffffadeffeefffddf5bdb1a8ba98ffddf5bdfffeffffeb7bffbb7d6f7ff7ba98b1a8ff7fffffffdfffff8b1a8ba9ffffffef17531635316351754c58d45dd45d4c58efadeffe1635175351753163beb7bffb6f7ff77dffffffdfffffffff7bffbbebdeffeefaffddf5bdc58d45d4bbeb7bff77d6f7ff53163517a98b1a8bd45d4c5898b1a8ba63517531efadeffef5bdffddfffffffbc58d45d4c58d45d4efadeffe51753163ffffff7fa98b1a8b6a2ea62c4c58d45d635175315bdffddf98b1a8baf77d6f7fefadeffe58d45d4cbbeb7bffffddf5bdc6a2ea626f7ff77dea62c6a2feffffff6351753198b1a8ba35175316c58d45d4bdffddf5fbbeb7bfc58d45d4fffffff731635175a62c6a2ec6a2ea62fddf5bdf2c6a2ea64c58d45dbbeb7bff63517531 (j * 32 + n / 65536 % 32) = true → n % 3 ≠ 2 → ∃ m : ℕ, let e := ((Finset.range m).filter (fun i => collatzStep^[i] n % 2 = 0)).card; let o := ((Finset.range m).filter (fun i => collatzStep^[i] n % 2 = 1)).card; 3001 ^ o < 2 ^ e * 1000 ^ o

def H3 : Prop := ∀ n : ℕ, 50000 ≤ n → let j := ([511,751,1255,1695,2527,3055,3739,4123,4763,5147,6171,6811,7151,7679,8027,8703,8955,9695,9967,10719,10983,11495,11931,12315,13031,13823,14815,15079,15615,16111,16895,17639,18075,18495,18943,19195,19967,20315,21019,21231,22043,22783,23207,23535,24063,24315,25087,25339,26079,26855,27295,27631,28391,29183,29351,29927,30439,31399,31999,32495,32831,33439,33775,34303,35295,35823,36507,37343,37535,38119,38939,39423,39663,40447,40699,41471,41967,42655,43487,43687,44015,44543,44783,45727,46559,47131,47771,47867,48667,49819,50011,50655,51035,51867,52207,52891,53083,53787,54299,54811,55359,55975,56575,56987,57823,58095,58847,59119,59903,60399,60927,61159,61695,62111,62695,63207,64155,64575,65051] : List ℕ).idxOf (n % 65536); j < 119 → Nat.testBit 0x45d4c58dfadeffeeffeefadefffffff72c6a2ea6ffbbeb7bc58d45d4fbbeb7bf5bdffddf77d6f7ffffffffff1a8ba98b5bdffddfd45d4c58adeffeefdffddf5bffffffffff7fffffffeefade98b1a8ba8d45d4c5eefadeffb7bffbbedffddf5b98b1a8ba62c6a2eaea62c6a275316351ffbbeb7bdf5bdffd98b1a8babeb7bffbff7fffff17531635f5bdffddfdffffff5bdffddfffffefff35175316d45d4c58ffffdffffffffdffea62c6a2ffffffff98b1a8ba5d4c58d4adeffeef58d45d4c1753163598b1a8baeffeefadfffff7ffffefffffb7bffbbefffff7ff8b1a8ba9ea62c6a2517531637bffbbebf5bdffddffdfffffa98b1a8bf5bdffdddeffeefa635175318ba98b1a17531635ea62c6a2a62c6a2ec6a2ea62fffffeffeefadefffeffffff35175316df5bdffdeb7bffbbfddf5bdffffbffffeb7bffbbfffff7ff5d4c58d4fffffdff51753163eefadeffffffffffd45d4c5875316351ea62c6a2ffbfffff45d4c58d35175316fffffdfff7ff77d6ddf5bdffa2ea62c6d45d4c5875316351eb7bffbbdffddf5bf7ff77d677d6f7ff98b1a8bac6a2ea62ffff7fff31635175ddf5bdff8ba98b1a63517531f77d6f7fffefffffffffffffa98b1a8bffbbeb7bfffffdffbdffddf5d4c58d4558d45d4cf7ff77d66a2ea62c (j * 32 + n / 65536 % 32) = true → n % 3 ≠ 2 → ∃ m : ℕ, let e := ((Finset.range m).filter (fun i => collatzStep^[i] n % 2 = 0)).card; let o := ((Finset.range m).filter (fun i => collatzStep^[i] n % 2 = 1)).card; 3001 ^ o < 2 ^ e * 1000 ^ o

def H4 : Prop := ∀ n : ℕ, 50000 ≤ n → let j := ([667,763,1279,1767,2559,3099,3751,4351,4767,5351,6399,6823,7195,7707,8175,8859,9243,9727,10303,10751,10991,11519,11935,12767,13039,13983,14847,15087,15871,16219,17051,17663,18079,18663,19103,19439,19995,20735,21147,21531,22175,23007,23271,23579,24091,24411,25243,25435,26111,26879,27367,28159,28399,29211,29415,29951,30783,31463,32255,32507,33247,33511,33819,34459,35327,35867,36583,37375,37543,38143,38975,39579,39963,40475,40795,41631,42011,42735,43519,43751,44059,44571,44891,45807,46591,47359,47783,48191,48799,49823,50159,50687,51263,51879,52251,52895,53503,53915,54503,54943,55551,56039,56799,56991,57855,58107,58879,59227,60071,60443,61083,61167,61919,62183,62975,63743,64231,64767,65263] : List ℕ).idxOf (n % 65536); j < 119 → Nat.testBit 0x4c58d45dffbbeb7b7fffffff2ea62c6ac6a2ea62a62c6a2ea98b1a8b4c58d45d163517538d45d4c562c6a2eaea62c6a27fffffff2ea62c6afddf5bdfefffffff75316351a62c6a2e7ff77d6fefffffff45d4c58dfdffffffc58d45d48ba98b1aadeffeefd45d4c58ffeefadeffbbeb7b351753168b1a8ba97ff77d6fa2ea62c67bffbbebc58d45d45d4c58d4ffffffffea62c6a2deffeefaba98b1a88d45d4c5ffffffff75316351ffffffff51753163eb7bffbbdeffeefafadeffee7bffbbeb62c6a2ea98b1a8baa98b1a8bfadeffee17531635fadeffeefadeffee6f7ff77dfadeffeeba98b1a8c58d45d4351753167d6f7ff7ffffffffd45d4c5835175316fadeffee5d4c58d4f5bdffdd8b1a8ba9ffddf5bd53163517df5bdffd51753163f77d6f7f8ba98b1affff7fffa2ea62c6fadeffeefeffffffbbeb7bffdffddf5bf77d6f7f5bdffddf58d45d4ceb7bffbb8d45d4c55d4c58d46a2ea62c35175316a98b1a8b31635175ffffffffbeb7bffbffffffffffffffffffffffefa8ba98b1fbbeb7bffddf5bdfc58d45d4ffffffdfa98b1a8bddf5bdfffffffffe635175315175316358d45d4c4c58d45dffddf5bdc6a2ea62eb7bffbb8d45d4c55d4c58d445d4c58d4c58d45dfffffff7d45d4c58ff77d6f75d4c58d4eb7bffbb (j * 32 + n / 65536 % 32) = true → n % 3 ≠ 2 → ∃ m : ℕ, let e := ((Finset.range m).filter (fun i => collatzStep^[i] n % 2 = 0)).card; let o := ((Finset.range m).filter (fun i => collatzStep^[i] n % 2 = 1)).card; 3001 ^ o < 2 ^ e * 1000 ^ o

section

private def terrasCert : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | fuel + 1, x, e, o =>
    if 3001 ^ o < 2 ^ e * 1000 ^ o then true
    else if x % 2 = 0 then
      decide (e < 21) && terrasCert fuel (x / 2) (e + 1) o
    else
      terrasCert fuel (3 * x + 1) e (o + 1)

private lemma terrasCert_sound (fuel r k : ℕ)
    (hek : ((Finset.range k).filter (fun i => collatzStep^[i] r % 2 = 0)).card ≤ 21)
    (hcert : terrasCert fuel (collatzStep^[k] r)
      ((Finset.range k).filter (fun i => collatzStep^[i] r % 2 = 0)).card
      ((Finset.range k).filter (fun i => collatzStep^[i] r % 2 = 1)).card = true) :
    ∃ m0 : ℕ,
      ((Finset.range m0).filter (fun i => collatzStep^[i] r % 2 = 0)).card ≤ 21 ∧
      3001 ^ ((Finset.range m0).filter (fun i => collatzStep^[i] r % 2 = 1)).card <
        2 ^ ((Finset.range m0).filter (fun i => collatzStep^[i] r % 2 = 0)).card *
        1000 ^ ((Finset.range m0).filter (fun i => collatzStep^[i] r % 2 = 1)).card := by
  induction fuel generalizing k with
  | zero => simp [terrasCert] at hcert
  | succ fuel ih =>
    unfold terrasCert at hcert
    split_ifs at hcert with hwin hpar
    · exact ⟨k, hek, hwin⟩
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hcert
      rcases hcert with ⟨hlt, hrest⟩
      have hni0 : k ∉ (Finset.range k).filter (fun i => collatzStep^[i] r % 2 = 0) := by simp
      have he_succ : ((Finset.range (k + 1)).filter (fun i => collatzStep^[i] r % 2 = 0)).card =
          ((Finset.range k).filter (fun i => collatzStep^[i] r % 2 = 0)).card + 1 := by
        rw [Finset.range_add_one, Finset.filter_insert]
        simp [hpar, Finset.card_insert_of_notMem hni0]
      have ho_succ : ((Finset.range (k + 1)).filter (fun i => collatzStep^[i] r % 2 = 1)).card =
          ((Finset.range k).filter (fun i => collatzStep^[i] r % 2 = 1)).card := by
        rw [Finset.range_add_one, Finset.filter_insert]
        simp [hpar]
      have hstep : collatzStep^[k + 1] r = collatzStep^[k] r / 2 := by
        rw [Function.iterate_succ_apply', collatzStep, if_pos (Nat.even_iff.mpr hpar)]
      apply ih (k + 1) (by omega)
      rw [hstep, he_succ, ho_succ]
      exact hrest
    · have hodd : collatzStep^[k] r % 2 = 1 := by omega
      have hni1 : k ∉ (Finset.range k).filter (fun i => collatzStep^[i] r % 2 = 1) := by simp
      have he_succ : ((Finset.range (k + 1)).filter (fun i => collatzStep^[i] r % 2 = 0)).card =
          ((Finset.range k).filter (fun i => collatzStep^[i] r % 2 = 0)).card := by
        rw [Finset.range_add_one, Finset.filter_insert]
        simp [hpar]
      have ho_succ : ((Finset.range (k + 1)).filter (fun i => collatzStep^[i] r % 2 = 1)).card =
          ((Finset.range k).filter (fun i => collatzStep^[i] r % 2 = 1)).card + 1 := by
        rw [Finset.range_add_one, Finset.filter_insert]
        simp [hodd, Finset.card_insert_of_notMem hni1]
      have hstep : collatzStep^[k + 1] r = 3 * collatzStep^[k] r + 1 := by
        rw [Function.iterate_succ_apply', collatzStep, if_neg (by rw [Nat.even_iff]; exact hpar)]
      apply ih (k + 1) (by omega)
      rw [hstep, he_succ, ho_succ]
      exact hcert

private def checkRowAux (mask off r16 : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | rem + 1, q =>
    (mask.testBit (off + q) || terrasCert 36 (r16 + 65536 * q) 0 0) &&
    checkRowAux mask off r16 rem (q + 1)

private lemma checkRowAux_sound (mask off r16 rem q : ℕ)
    (hchk : checkRowAux mask off r16 rem q = true) :
    ∀ k, k < rem → mask.testBit (off + (q + k)) = true ∨ terrasCert 36 (r16 + 65536 * (q + k)) 0 0 = true := by
  induction rem generalizing q with
  | zero => intro k hk; omega
  | succ rem ih =>
    simp only [checkRowAux, Bool.and_eq_true, Bool.or_eq_true] at hchk
    rcases hchk with ⟨hhead, htail⟩
    intro k hk
    cases k with
    | zero => simpa using hhead
    | succ k =>
      have hres := ih (q + 1) htail k (by omega)
      simpa [Nat.add_assoc, show q + 1 + k = q + (k + 1) by omega] using hres

private def checkBlockAux (mask : ℕ) : List ℕ → ℕ → Bool
  | [], _ => true
  | r16 :: rs, idx =>
    checkRowAux mask (idx * 32) r16 32 0 &&
    checkBlockAux mask rs (idx + 1)

private lemma checkBlockAux_sound (mask : ℕ) (rs : List ℕ) (idx r16 q : ℕ)
    (hchk : checkBlockAux mask rs idx = true)
    (hmem : r16 ∈ rs) (hq : q < 32) :
    mask.testBit ((idx + rs.idxOf r16) * 32 + q) = true ∨ terrasCert 36 (r16 + 65536 * q) 0 0 = true := by
  induction rs generalizing idx with
  | nil => simp at hmem
  | cons x xs ih =>
    simp only [checkBlockAux, Bool.and_eq_true] at hchk
    rcases hchk with ⟨hhead, htail⟩
    by_cases hrx : r16 = x
    · subst hrx
      have hrow := checkRowAux_sound mask (idx * 32) r16 32 0 hhead q hq
      simpa using hrow
    · have hmem' : r16 ∈ xs := by
        rcases List.mem_cons.mp hmem with h | h
        · exact absurd h hrx
        · exact h
      have hidx : (x :: xs).idxOf r16 = xs.idxOf r16 + 1 := by
        simp [Ne.symm hrx]
      have hsub := ih (idx + 1) htail hmem'
      rw [hidx, show idx + (xs.idxOf r16 + 1) = (idx + 1) + xs.idxOf r16 by omega]
      exact hsub

private lemma chk0 : checkBlockAux 0xa8ba98b175316351d45d4c58a98b1a8b98b1a8ba7bffbbebfddf5bdf3517531658d45d4c45d4c58dfff7ffffb1a8ba98eb7bffbbb7bffbbe17531635bffbbeb77fffffffdeffeefafddf5bdffbbeb7bfbffbbeb77bffbbebadeffeef4c58d45d98b1a8bab7bffbbeadeffeefd4c58d45adeffeef8d45d4c5b1a8ba98bffbbeb7b7bffbbe63517531ffdfffffba98b1a858d45d4c8ba98b1a98b1a8baadeffeefd45d4c58eefadefff5bdffddadeffeeff5bdffdd4c58d45d4c58d45dd45d4c58f7ff77d68ba98b1aadeffeefc6a2ea627531635177d6f7ffd45d4c58efadeffedeffeefa635175317ff77d6fffbbeb7b1a8ba98ba8ba98b17ff77d6f45d4c58dffffdfffd45d4c58df5bdffdea62c6a22ea62c6affffffef31635175fffffdfffadeffeedf5bdffd1a8ba98bffffbffffffff7ffdffddf5b1753163535175316a62c6a2ec58d45d41a8ba98bffffff7f16351753c6a2ea62df5bdffd77d6f7ff517531638b1a8ba9eb7bffbb53163517fddf5bdfdf5bdffdffff7ffffddf5bdffffffeff7bffbbeb531635178d45d4c55d4c58d42c6a2ea658d45d4cffffff7fffffffeffbbeb7bffddf5bdfffffff7fa8ba98b18ba98b1a4c58d45dbdffddf577d6f7ffea62c6a2ffddf5bd6a2ea62c35175316efadeffeff77d6f7f77d6f7f ([27,671,1007,1503,1883,2715,3327,3823,4575,4839,5659,6623,6887,7423,7839,8219,8935,9447,9883,10471,10911,11003,11775,12015,12955,13543,14055,15003,15099,15899,16367,17243,17887,18151,18687,19175,19483,20123,20959,21151,21759,22247,23039,23279,23807,24219,24603,25319,25627,26271,27103,27375,28187,28699,29339,29423,30175,31231,31483,32411,32751,33279,33519,34023,34463,35483,36095,36591,37403,37615,38559,39167,39591,39999,40603,40987,41703,42463,43239,43675,43759,44263,44703,45567,46107,46751,47583,47847,48383,49179,49895,50203,50919,51679,51943,52455,52903,53727,53927,54527,55015,55775,56047,56831,57083,58011,58395,59039,59455,60135,60647,61087,61275,61951,62191,63003,63967,64239,64991,65519] : List ℕ) 0 = true := by
  decide +kernel

private lemma chk1 : checkBlockAux 0xfffffffd98b1a8bafffdffffbfffffffb7bffbbeffeefaded4c58d454c58d45d2c6a2ea6eb7bffbbffffffffd4c58d452c6a2ea6a62c6a2ed4c58d45effeefad98b1a8baffff7fffb1a8ba985d4c58d4deffeefaea62c6a21a8ba98b7d6f7ff72ea62c6afdffffff75316351bffbbeb7a98b1a8bff77d6f7feffffffa98b1a8bfffffeffd4c58d45effeefadff7fffffb1a8ba9845d4c58dbeb7bffbeffeefadf7ff77d65d4c58d4fddf5bdf2ea62c6a8ba98b1aff7fffffadeffeefffddf5bdb1a8ba98ffddf5bdfffeffffeb7bffbb7d6f7ff7ba98b1a8ff7fffffffdfffff8b1a8ba9ffffffef17531635316351754c58d45dd45d4c58efadeffe1635175351753163beb7bffb6f7ff77dffffffdfffffffff7bffbbebdeffeefaffddf5bdc58d45d4bbeb7bff77d6f7ff53163517a98b1a8bd45d4c5898b1a8ba63517531efadeffef5bdffddfffffffbc58d45d4c58d45d4efadeffe51753163ffffff7fa98b1a8b6a2ea62c4c58d45d635175315bdffddf98b1a8baf77d6f7fefadeffe58d45d4cbbeb7bffffddf5bdc6a2ea626f7ff77dea62c6a2feffffff6351753198b1a8ba35175316c58d45d4bdffddf5fbbeb7bfc58d45d4fffffff731635175a62c6a2ec6a2ea62fddf5bdf2c6a2ea64c58d45dbbeb7bff63517531 ([63,743,1051,1691,2111,2811,3583,3931,4607,4847,5791,6655,6895,7647,7919,8255,8943,9471,9887,10495,10919,11291,11803,12123,12959,13791,14591,15015,15387,16031,16447,17435,17919,18267,18911,19183,19711,20135,20991,21159,21983,22591,23195,23291,24031,24223,25055,25327,25855,26687,27135,27387,28315,29151,29343,29723,30367,31387,31807,32415,32795,33435,33627,34047,34879,35559,36351,36699,37531,37915,38631,39391,39655,40191,40607,41439,41711,42495,43263,43679,43771,44287,44775,45723,46311,46823,47615,47855,48639,49663,49903,50431,50927,51711,51963,52479,52975,53759,53999,54783,55323,55807,56303,56859,57371,58087,58623,59111,59871,60155,60671,61095,61467,62107,62491,63135,63999,64495,65023] : List ℕ) 0 = true := by
  decide +kernel

private lemma chk2 : checkBlockAux 0x45d4c58dfadeffeeffeefadefffffff72c6a2ea6ffbbeb7bc58d45d4fbbeb7bf5bdffddf77d6f7ffffffffff1a8ba98b5bdffddfd45d4c58adeffeefdffddf5bffffffffff7fffffffeefade98b1a8ba8d45d4c5eefadeffb7bffbbedffddf5b98b1a8ba62c6a2eaea62c6a275316351ffbbeb7bdf5bdffd98b1a8babeb7bffbff7fffff17531635f5bdffddfdffffff5bdffddfffffefff35175316d45d4c58ffffdffffffffdffea62c6a2ffffffff98b1a8ba5d4c58d4adeffeef58d45d4c1753163598b1a8baeffeefadfffff7ffffefffffb7bffbbefffff7ff8b1a8ba9ea62c6a2517531637bffbbebf5bdffddffdfffffa98b1a8bf5bdffdddeffeefa635175318ba98b1a17531635ea62c6a2a62c6a2ec6a2ea62fffffeffeefadefffeffffff35175316df5bdffdeb7bffbbfddf5bdffffbffffeb7bffbbfffff7ff5d4c58d4fffffdff51753163eefadeffffffffffd45d4c5875316351ea62c6a2ffbfffff45d4c58d35175316fffffdfff7ff77d6ddf5bdffa2ea62c6d45d4c5875316351eb7bffbbdffddf5bf7ff77d677d6f7ff98b1a8bac6a2ea62ffff7fff31635175ddf5bdff8ba98b1a63517531f77d6f7fffefffffffffffffa98b1a8bffbbeb7bfffffdffbdffddf5d4c58d4558d45d4cf7ff77d66a2ea62c ([511,751,1255,1695,2527,3055,3739,4123,4763,5147,6171,6811,7151,7679,8027,8703,8955,9695,9967,10719,10983,11495,11931,12315,13031,13823,14815,15079,15615,16111,16895,17639,18075,18495,18943,19195,19967,20315,21019,21231,22043,22783,23207,23535,24063,24315,25087,25339,26079,26855,27295,27631,28391,29183,29351,29927,30439,31399,31999,32495,32831,33439,33775,34303,35295,35823,36507,37343,37535,38119,38939,39423,39663,40447,40699,41471,41967,42655,43487,43687,44015,44543,44783,45727,46559,47131,47771,47867,48667,49819,50011,50655,51035,51867,52207,52891,53083,53787,54299,54811,55359,55975,56575,56987,57823,58095,58847,59119,59903,60399,60927,61159,61695,62111,62695,63207,64155,64575,65051] : List ℕ) 0 = true := by
  decide +kernel

private lemma chk3 : checkBlockAux 0x4c58d45dffbbeb7b7fffffff2ea62c6ac6a2ea62a62c6a2ea98b1a8b4c58d45d163517538d45d4c562c6a2eaea62c6a27fffffff2ea62c6afddf5bdfefffffff75316351a62c6a2e7ff77d6fefffffff45d4c58dfdffffffc58d45d48ba98b1aadeffeefd45d4c58ffeefadeffbbeb7b351753168b1a8ba97ff77d6fa2ea62c67bffbbebc58d45d45d4c58d4ffffffffea62c6a2deffeefaba98b1a88d45d4c5ffffffff75316351ffffffff51753163eb7bffbbdeffeefafadeffee7bffbbeb62c6a2ea98b1a8baa98b1a8bfadeffee17531635fadeffeefadeffee6f7ff77dfadeffeeba98b1a8c58d45d4351753167d6f7ff7ffffffffd45d4c5835175316fadeffee5d4c58d4f5bdffdd8b1a8ba9ffddf5bd53163517df5bdffd51753163f77d6f7f8ba98b1affff7fffa2ea62c6fadeffeefeffffffbbeb7bffdffddf5bf77d6f7f5bdffddf58d45d4ceb7bffbb8d45d4c55d4c58d46a2ea62c35175316a98b1a8b31635175ffffffffbeb7bffbffffffffffffffffffffffefa8ba98b1fbbeb7bffddf5bdfc58d45d4ffffffdfa98b1a8bddf5bdfffffffffe635175315175316358d45d4c4c58d45dffddf5bdc6a2ea62eb7bffbb8d45d4c55d4c58d445d4c58d4c58d45dfffffff7d45d4c58ff77d6f75d4c58d4eb7bffbb ([667,763,1279,1767,2559,3099,3751,4351,4767,5351,6399,6823,7195,7707,8175,8859,9243,9727,10303,10751,10991,11519,11935,12767,13039,13983,14847,15087,15871,16219,17051,17663,18079,18663,19103,19439,19995,20735,21147,21531,22175,23007,23271,23579,24091,24411,25243,25435,26111,26879,27367,28159,28399,29211,29415,29951,30783,31463,32255,32507,33247,33511,33819,34459,35327,35867,36583,37375,37543,38143,38975,39579,39963,40475,40795,41631,42011,42735,43519,43751,44059,44571,44891,45807,46591,47359,47783,48191,48799,49823,50159,50687,51263,51879,52251,52895,53503,53915,54503,54943,55551,56039,56799,56991,57855,58107,58879,59227,60071,60443,61083,61167,61919,62183,62975,63743,64231,64767,65263] : List ℕ) 0 = true := by
  decide +kernel

private lemma split_surv16 :
    ∀ r ∈ (([27,63,231,255,479,511,539,667,671,679,743,751,763,859,1007] : List ℕ).flatMap (fun r10 => (List.range 64).map (fun t => r10 + 1024 * t))),
      r % 8192 ∉ ([231,255,539,679,1087,1563,1703,1787,2031,2075,2587,2907,3135,3551,3835,4079,4159,4327,4859,4955,5103,5183,5787,5799,5871,5883,5979,6127,6375,6683,6815,7003,7399,7847,7911] : List ℕ) → r % 32768 ∉ ([1775,2279,2303,2719,2727,2799,3303,3611,3743,5599,5631,6907,9051,9959,10075,11943,12543,12827,12967,13567,13851,14399,15343,15839,16027,16123,16863,17147,20199,20507,21223,23615,24303,24559,24639,25247,25583,25831,26267,27291,30747,31771,32603] : List ℕ) → r ∉ ([479,859,1535,2791,3815,4635,4775,5375,5863,6207,7231,7835,7931,8671,8863,9199,10907,11247,12007,12799,13339,14363,15423,16411,17055,17127,17135,17391,18159,19099,19111,19687,20127,20207,21735,22015,22555,26343,26351,26459,27303,27675,27879,27903,28319,28327,28507,28927,30207,30235,30975,31199,31471,31727,32223,32283,33531,34271,34535,34651,35579,36519,36891,37119,37607,38427,39919,40415,40687,40943,41023,41627,41723,42215,42239,42651,43071,44699,45083,45535,45799,48155,48879,48987,49135,49215,50407,50843,50847,51431,51455,51871,51951,52735,52763,53919,54751,55963,56059,56347,57179,58203,59623,59647,60063,60143,60955,61979,62119,62719,62943,63551,64167,64251,65179,65183,65275] : List ℕ) →
      r ∈ ([27,671,1007,1503,1883,2715,3327,3823,4575,4839,5659,6623,6887,7423,7839,8219,8935,9447,9883,10471,10911,11003,11775,12015,12955,13543,14055,15003,15099,15899,16367,17243,17887,18151,18687,19175,19483,20123,20959,21151,21759,22247,23039,23279,23807,24219,24603,25319,25627,26271,27103,27375,28187,28699,29339,29423,30175,31231,31483,32411,32751,33279,33519,34023,34463,35483,36095,36591,37403,37615,38559,39167,39591,39999,40603,40987,41703,42463,43239,43675,43759,44263,44703,45567,46107,46751,47583,47847,48383,49179,49895,50203,50919,51679,51943,52455,52903,53727,53927,54527,55015,55775,56047,56831,57083,58011,58395,59039,59455,60135,60647,61087,61275,61951,62191,63003,63967,64239,64991,65519] : List ℕ) ∨ r ∈ ([63,743,1051,1691,2111,2811,3583,3931,4607,4847,5791,6655,6895,7647,7919,8255,8943,9471,9887,10495,10919,11291,11803,12123,12959,13791,14591,15015,15387,16031,16447,17435,17919,18267,18911,19183,19711,20135,20991,21159,21983,22591,23195,23291,24031,24223,25055,25327,25855,26687,27135,27387,28315,29151,29343,29723,30367,31387,31807,32415,32795,33435,33627,34047,34879,35559,36351,36699,37531,37915,38631,39391,39655,40191,40607,41439,41711,42495,43263,43679,43771,44287,44775,45723,46311,46823,47615,47855,48639,49663,49903,50431,50927,51711,51963,52479,52975,53759,53999,54783,55323,55807,56303,56859,57371,58087,58623,59111,59871,60155,60671,61095,61467,62107,62491,63135,63999,64495,65023] : List ℕ) ∨
      r ∈ ([511,751,1255,1695,2527,3055,3739,4123,4763,5147,6171,6811,7151,7679,8027,8703,8955,9695,9967,10719,10983,11495,11931,12315,13031,13823,14815,15079,15615,16111,16895,17639,18075,18495,18943,19195,19967,20315,21019,21231,22043,22783,23207,23535,24063,24315,25087,25339,26079,26855,27295,27631,28391,29183,29351,29927,30439,31399,31999,32495,32831,33439,33775,34303,35295,35823,36507,37343,37535,38119,38939,39423,39663,40447,40699,41471,41967,42655,43487,43687,44015,44543,44783,45727,46559,47131,47771,47867,48667,49819,50011,50655,51035,51867,52207,52891,53083,53787,54299,54811,55359,55975,56575,56987,57823,58095,58847,59119,59903,60399,60927,61159,61695,62111,62695,63207,64155,64575,65051] : List ℕ) ∨ r ∈ ([667,763,1279,1767,2559,3099,3751,4351,4767,5351,6399,6823,7195,7707,8175,8859,9243,9727,10303,10751,10991,11519,11935,12767,13039,13983,14847,15087,15871,16219,17051,17663,18079,18663,19103,19439,19995,20735,21147,21531,22175,23007,23271,23579,24091,24411,25243,25435,26111,26879,27367,28159,28399,29211,29415,29951,30783,31463,32255,32507,33247,33511,33819,34459,35327,35867,36583,37375,37543,38143,38975,39579,39963,40475,40795,41631,42011,42735,43519,43751,44059,44571,44891,45807,46591,47359,47783,48191,48799,49823,50159,50687,51263,51879,52251,52895,53503,53915,54503,54943,55551,56039,56799,56991,57855,58107,58879,59227,60071,60443,61083,61167,61919,62183,62975,63743,64231,64767,65263] : List ℕ) := by
  decide +kernel

private lemma close_of_cert (n : ℕ) (hcert : terrasCert 36 (n % 65536 + 65536 * (n / 65536 % 32)) 0 0 = true) :
    ∃ m : ℕ,
      let e := ((Finset.range m).filter (fun i => collatzStep^[i] n % 2 = 0)).card
      let o := ((Finset.range m).filter (fun i => collatzStep^[i] n % 2 = 1)).card
      3001 ^ o < 2 ^ e * 1000 ^ o := by
  set r := n % 65536 + 65536 * (n / 65536 % 32)
  have hcert0 : terrasCert 36 (collatzStep^[0] r)
      ((Finset.range 0).filter (fun i => collatzStep^[i] r % 2 = 0)).card
      ((Finset.range 0).filter (fun i => collatzStep^[i] r % 2 = 1)).card = true := by
    simpa using hcert
  obtain ⟨m0, he0, hr0⟩ := terrasCert_sound 36 r 0 (by simp) hcert0
  have hmod_nr : n % 2 ^ 21 = r % 2 ^ 21 := by
    have hr_eq : r = n % 2097152 := by
      have h1 : n % 2097152 % 65536 = n % 65536 := Nat.mod_mod_of_dvd n ⟨32, by norm_num⟩
      have h2 : n % 2097152 / 65536 = n / 65536 % 32 := by
        rw [show (2097152 : ℕ) = 65536 * 32 by norm_num]
        exact Nat.mod_mul_right_div_self n 65536 32
      dsimp only [r]
      rw [← h1, ← h2, Nat.mod_add_div]
    rw [hr_eq, show (2 : ℕ) ^ 21 = 2097152 by norm_num, Nat.mod_mod]
  exact lift_cert n r 21 m0 hmod_nr he0 hr0

theorem main : H1 → H2 → H3 → H4 → OMA.R_CollatzConjecture_collatz_conjecture_R2_H2_R1_H3_R1_H3_R1.H2 := by
  intro h1 h2 h3 h4 n hn h1024 h8192 h32768 h65536 hmod3
  have hlifts : n % 65536 ∈ ([27,63,231,255,479,511,539,667,671,679,743,751,763,859,1007] : List ℕ).flatMap (fun r10 => (List.range 64).map (fun t => r10 + 1024 * t)) := by
    refine List.mem_flatMap.2 ⟨n % 1024, h1024, List.mem_map.2 ⟨n % 65536 / 1024, List.mem_range.2 (by omega), ?_⟩⟩
    have hm : n % 65536 % 1024 = n % 1024 := Nat.mod_mod_of_dvd n ⟨64, by norm_num⟩
    omega
  have h8192' : n % 65536 % 8192 ∉ ([231,255,539,679,1087,1563,1703,1787,2031,2075,2587,2907,3135,3551,3835,4079,4159,4327,4859,4955,5103,5183,5787,5799,5871,5883,5979,6127,6375,6683,6815,7003,7399,7847,7911] : List ℕ) := by
    rwa [Nat.mod_mod_of_dvd n (by decide : 8192 ∣ 65536)]
  have h32768' : n % 65536 % 32768 ∉ ([1775,2279,2303,2719,2727,2799,3303,3611,3743,5599,5631,6907,9051,9959,10075,11943,12543,12827,12967,13567,13851,14399,15343,15839,16027,16123,16863,17147,20199,20507,21223,23615,24303,24559,24639,25247,25583,25831,26267,27291,30747,31771,32603] : List ℕ) := by
    rwa [Nat.mod_mod_of_dvd n (by decide : 32768 ∣ 65536)]
  have hq : n / 65536 % 32 < 32 := Nat.mod_lt _ (by norm_num)
  rcases split_surv16 (n % 65536) hlifts h8192' h32768' h65536 with m0 | m1 | m2 | m3
  · rcases checkBlockAux_sound 0xa8ba98b175316351d45d4c58a98b1a8b98b1a8ba7bffbbebfddf5bdf3517531658d45d4c45d4c58dfff7ffffb1a8ba98eb7bffbbb7bffbbe17531635bffbbeb77fffffffdeffeefafddf5bdffbbeb7bfbffbbeb77bffbbebadeffeef4c58d45d98b1a8bab7bffbbeadeffeefd4c58d45adeffeef8d45d4c5b1a8ba98bffbbeb7b7bffbbe63517531ffdfffffba98b1a858d45d4c8ba98b1a98b1a8baadeffeefd45d4c58eefadefff5bdffddadeffeeff5bdffdd4c58d45d4c58d45dd45d4c58f7ff77d68ba98b1aadeffeefc6a2ea627531635177d6f7ffd45d4c58efadeffedeffeefa635175317ff77d6fffbbeb7b1a8ba98ba8ba98b17ff77d6f45d4c58dffffdfffd45d4c58df5bdffdea62c6a22ea62c6affffffef31635175fffffdfffadeffeedf5bdffd1a8ba98bffffbffffffff7ffdffddf5b1753163535175316a62c6a2ec58d45d41a8ba98bffffff7f16351753c6a2ea62df5bdffd77d6f7ff517531638b1a8ba9eb7bffbb53163517fddf5bdfdf5bdffdffff7ffffddf5bdffffffeff7bffbbeb531635178d45d4c55d4c58d42c6a2ea658d45d4cffffff7fffffffeffbbeb7bffddf5bdfffffff7fa8ba98b18ba98b1a4c58d45dbdffddf577d6f7ffea62c6a2ffddf5bd6a2ea62c35175316efadeffeff77d6f7f77d6f7f _ 0 (n % 65536) (n / 65536 % 32) chk0 m0 hq with hbit | hcert
    · rw [Nat.zero_add] at hbit
      exact h1 n hn (List.idxOf_lt_length_of_mem m0) hbit hmod3
    · exact close_of_cert n hcert
  · rcases checkBlockAux_sound 0xfffffffd98b1a8bafffdffffbfffffffb7bffbbeffeefaded4c58d454c58d45d2c6a2ea6eb7bffbbffffffffd4c58d452c6a2ea6a62c6a2ed4c58d45effeefad98b1a8baffff7fffb1a8ba985d4c58d4deffeefaea62c6a21a8ba98b7d6f7ff72ea62c6afdffffff75316351bffbbeb7a98b1a8bff77d6f7feffffffa98b1a8bfffffeffd4c58d45effeefadff7fffffb1a8ba9845d4c58dbeb7bffbeffeefadf7ff77d65d4c58d4fddf5bdf2ea62c6a8ba98b1aff7fffffadeffeefffddf5bdb1a8ba98ffddf5bdfffeffffeb7bffbb7d6f7ff7ba98b1a8ff7fffffffdfffff8b1a8ba9ffffffef17531635316351754c58d45dd45d4c58efadeffe1635175351753163beb7bffb6f7ff77dffffffdfffffffff7bffbbebdeffeefaffddf5bdc58d45d4bbeb7bff77d6f7ff53163517a98b1a8bd45d4c5898b1a8ba63517531efadeffef5bdffddfffffffbc58d45d4c58d45d4efadeffe51753163ffffff7fa98b1a8b6a2ea62c4c58d45d635175315bdffddf98b1a8baf77d6f7fefadeffe58d45d4cbbeb7bffffddf5bdc6a2ea626f7ff77dea62c6a2feffffff6351753198b1a8ba35175316c58d45d4bdffddf5fbbeb7bfc58d45d4fffffff731635175a62c6a2ec6a2ea62fddf5bdf2c6a2ea64c58d45dbbeb7bff63517531 _ 0 (n % 65536) (n / 65536 % 32) chk1 m1 hq with hbit | hcert
    · rw [Nat.zero_add] at hbit
      exact h2 n hn (List.idxOf_lt_length_of_mem m1) hbit hmod3
    · exact close_of_cert n hcert
  · rcases checkBlockAux_sound 0x45d4c58dfadeffeeffeefadefffffff72c6a2ea6ffbbeb7bc58d45d4fbbeb7bf5bdffddf77d6f7ffffffffff1a8ba98b5bdffddfd45d4c58adeffeefdffddf5bffffffffff7fffffffeefade98b1a8ba8d45d4c5eefadeffb7bffbbedffddf5b98b1a8ba62c6a2eaea62c6a275316351ffbbeb7bdf5bdffd98b1a8babeb7bffbff7fffff17531635f5bdffddfdffffff5bdffddfffffefff35175316d45d4c58ffffdffffffffdffea62c6a2ffffffff98b1a8ba5d4c58d4adeffeef58d45d4c1753163598b1a8baeffeefadfffff7ffffefffffb7bffbbefffff7ff8b1a8ba9ea62c6a2517531637bffbbebf5bdffddffdfffffa98b1a8bf5bdffdddeffeefa635175318ba98b1a17531635ea62c6a2a62c6a2ec6a2ea62fffffeffeefadefffeffffff35175316df5bdffdeb7bffbbfddf5bdffffbffffeb7bffbbfffff7ff5d4c58d4fffffdff51753163eefadeffffffffffd45d4c5875316351ea62c6a2ffbfffff45d4c58d35175316fffffdfff7ff77d6ddf5bdffa2ea62c6d45d4c5875316351eb7bffbbdffddf5bf7ff77d677d6f7ff98b1a8bac6a2ea62ffff7fff31635175ddf5bdff8ba98b1a63517531f77d6f7fffefffffffffffffa98b1a8bffbbeb7bfffffdffbdffddf5d4c58d4558d45d4cf7ff77d66a2ea62c _ 0 (n % 65536) (n / 65536 % 32) chk2 m2 hq with hbit | hcert
    · rw [Nat.zero_add] at hbit
      exact h3 n hn (List.idxOf_lt_length_of_mem m2) hbit hmod3
    · exact close_of_cert n hcert
  · rcases checkBlockAux_sound 0x4c58d45dffbbeb7b7fffffff2ea62c6ac6a2ea62a62c6a2ea98b1a8b4c58d45d163517538d45d4c562c6a2eaea62c6a27fffffff2ea62c6afddf5bdfefffffff75316351a62c6a2e7ff77d6fefffffff45d4c58dfdffffffc58d45d48ba98b1aadeffeefd45d4c58ffeefadeffbbeb7b351753168b1a8ba97ff77d6fa2ea62c67bffbbebc58d45d45d4c58d4ffffffffea62c6a2deffeefaba98b1a88d45d4c5ffffffff75316351ffffffff51753163eb7bffbbdeffeefafadeffee7bffbbeb62c6a2ea98b1a8baa98b1a8bfadeffee17531635fadeffeefadeffee6f7ff77dfadeffeeba98b1a8c58d45d4351753167d6f7ff7ffffffffd45d4c5835175316fadeffee5d4c58d4f5bdffdd8b1a8ba9ffddf5bd53163517df5bdffd51753163f77d6f7f8ba98b1affff7fffa2ea62c6fadeffeefeffffffbbeb7bffdffddf5bf77d6f7f5bdffddf58d45d4ceb7bffbb8d45d4c55d4c58d46a2ea62c35175316a98b1a8b31635175ffffffffbeb7bffbffffffffffffffffffffffefa8ba98b1fbbeb7bffddf5bdfc58d45d4ffffffdfa98b1a8bddf5bdfffffffffe635175315175316358d45d4c4c58d45dffddf5bdc6a2ea62eb7bffbb8d45d4c55d4c58d445d4c58d4c58d45dfffffff7d45d4c58ff77d6f75d4c58d4eb7bffbb _ 0 (n % 65536) (n / 65536 % 32) chk3 m3 hq with hbit | hcert
    · rw [Nat.zero_add] at hbit
      exact h4 n hn (List.idxOf_lt_length_of_mem m3) hbit hmod3
    · exact close_of_cert n hcert

end

end OMA.R_CollatzConjecture_collatz_conjecture_R2_H2_R1_H3_R1_H3_R1_H2_R1
