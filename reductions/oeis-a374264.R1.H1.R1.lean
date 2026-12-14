import OMAReductions.R_oeis_a374264_R1

-- Credit: @Oceanswave
namespace OMA.R_oeis_a374264_R1_H1_R1

open OMA.S_oeis_a374264

-- For each remaining length it suffices to give the binary pattern p itself.
-- There is no need to evaluate the index of p in the sequence of primes.
def H1 : Prop := ∀ n : ℕ, 11 ≤ n → n ≤ 50 →
    ∃ p : ℕ, (∀ b : Fin (n+1), 2 ≤ b.val → (baseVal p b.val).Prime) ∧
      ¬ (baseVal p (n+1)).Prime

def H2 : Prop := ∀ n : ℕ, 51 ≤ n → n ≤ 100 →
    ∃ p : ℕ, (∀ b : Fin (n+1), 2 ≤ b.val → (baseVal p b.val).Prime) ∧
      ¬ (baseVal p (n+1)).Prime

lemma index_of_pattern (n p : ℕ) (hn : 2 ≤ n)
    (good : ∀ b : Fin (n+1), 2 ≤ b.val → (baseVal p b.val).Prime)
    (bad : ¬ (baseVal p (n+1)).Prime) : ∃ m : ℕ, 1 ≤ m ∧ A374167 m = n := by
  have hp : p.Prime := by
    simpa [baseVal, Nat.ofDigits_digits] using good ⟨2, by omega⟩ (by exact le_rfl)
  refine ⟨Nat.count Nat.Prime p + 1, by omega, ?_⟩
  simp only [A374167, Nat.add_sub_cancel, Nat.nth_count hp]
  let S : Set ℕ := {b | 2 ≤ b ∧ ¬ (baseVal p b).Prime}
  have mem : n+1 ∈ S := ⟨by omega, bad⟩
  have eq : sInf S = n+1 := by
    refine le_antisymm (csInf_le (OrderBot.bddBelow _) mem) (le_csInf ⟨_,mem⟩ ?_)
    intro b hb
    by_contra! h
    exact hb.2 (good ⟨b,h⟩ hb.1)
  change sInf S - 1 = n
  omega

-- The prime indices for the binary patterns come from the OEIS A374264 b-file.

-- The Lucas certificate lemma is from GaussianSquares in the A263979 proof.

theorem binary_power {M : Type*} [Monoid M] (n : ℕ) (a : M) :
    npowBinRec n a = a ^ n := by
  induction n with
  | zero => simp [npowBinRec_zero]
  | succ n ih => rw [npowBinRec_succ, ih, pow_succ]

/-- A Lucas witness, complete prime-power factorization of p−1 and modular
order checks imply primality. The modular powers use repeated squaring. -/
theorem pratt (p w : ℕ) (f : List ({q : ℕ // q.Prime} × ℕ))
    (factorization : (f.map (fun x => (x.1 : ℕ) ^ x.2)).prod = p - 1)
    (check : npowBinRec (p - 1) (w : ZMod p) = 1 ∧
      f.all (fun x => decide (npowBinRec ((p-1)/(x.1:ℕ)) (w : ZMod p) ≠ 1)) = true) :
    p.Prime := by
  apply lucas_primality p (w:ZMod p)
  · rw [← binary_power]
    exact check.1
  · intro q hq hd
    rw [← factorization] at hd
    obtain ⟨b,hb,hdiv⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    obtain ⟨⟨⟨r,hr⟩,e⟩,hme,rfl⟩ := List.mem_map.mp hb
    have heq : q = r := (Nat.prime_dvd_prime_iff_eq hq hr).mp (hq.dvd_of_dvd_pow hdiv)
    subst q
    rw [← binary_power]
    exact of_decide_eq_true ((List.all_eq_true.mp check.2) _ hme)

theorem prime2 : Nat.Prime 2 := by norm_num

theorem prime5 : Nat.Prime 5 := by norm_num

theorem prime179 : Nat.Prime 179 := by norm_num

theorem prime3581 : Nat.Prime 3581 :=
  pratt 3581 2 [(⟨_,prime2⟩,2), (⟨_,prime5⟩,1), (⟨_,prime179⟩,1)] (by decide) (by decide)

theorem prime28649 : Nat.Prime 28649 :=
  pratt 28649 3 [(⟨_,prime2⟩,3), (⟨_,prime3581⟩,1)] (by decide) (by decide)

theorem prime3 : Nat.Prime 3 := by norm_num

theorem prime31 : Nat.Prime 31 := by norm_num

theorem prime15377 : Nat.Prime 15377 :=
  pratt 15377 3 [(⟨_,prime2⟩,4), (⟨_,prime31⟩,2)] (by decide) (by decide)

theorem prime123017 : Nat.Prime 123017 :=
  pratt 123017 3 [(⟨_,prime2⟩,3), (⟨_,prime15377⟩,1)] (by decide) (by decide)

theorem prime6642919 : Nat.Prime 6642919 :=
  pratt 6642919 3 [(⟨_,prime2⟩,1), (⟨_,prime3⟩,3), (⟨_,prime123017⟩,1)] (by decide) (by decide)

theorem prime37 : Nat.Prime 37 := by norm_num

theorem prime7 : Nat.Prime 7 := by norm_num

theorem prime144061 : Nat.Prime 144061 :=
  pratt 144061 2 [(⟨_,prime2⟩,2), (⟨_,prime3⟩,1), (⟨_,prime5⟩,1), (⟨_,prime7⟩,4)] (by decide) (by decide)

theorem prime341136449 : Nat.Prime 341136449 :=
  pratt 341136449 3 [(⟨_,prime2⟩,6), (⟨_,prime37⟩,1), (⟨_,prime144061⟩,1)] (by decide) (by decide)

theorem prime1153 : Nat.Prime 1153 := by norm_num

theorem prime61 : Nat.Prime 61 := by norm_num

theorem prime25621 : Nat.Prime 25621 :=
  pratt 25621 10 [(⟨_,prime2⟩,2), (⟨_,prime3⟩,1), (⟨_,prime5⟩,1), (⟨_,prime7⟩,1), (⟨_,prime61⟩,1)] (by decide) (by decide)

theorem prime7385253251 : Nat.Prime 7385253251 :=
  pratt 7385253251 2 [(⟨_,prime2⟩,1), (⟨_,prime5⟩,3), (⟨_,prime1153⟩,1), (⟨_,prime25621⟩,1)] (by decide) (by decide)

theorem prime29 : Nat.Prime 29 := by norm_num

theorem prime13 : Nat.Prime 13 := by norm_num

theorem prime2089 : Nat.Prime 2089 :=
  pratt 2089 7 [(⟨_,prime2⟩,3), (⟨_,prime3⟩,2), (⟨_,prime29⟩,1)] (by decide) (by decide)

theorem prime2932957 : Nat.Prime 2932957 :=
  pratt 2932957 2 [(⟨_,prime2⟩,2), (⟨_,prime3⟩,3), (⟨_,prime13⟩,1), (⟨_,prime2089⟩,1)] (by decide) (by decide)

theorem prime91860213241 : Nat.Prime 91860213241 :=
  pratt 91860213241 14 [(⟨_,prime2⟩,3), (⟨_,prime3⟩,3), (⟨_,prime5⟩,1), (⟨_,prime29⟩,1), (⟨_,prime2932957⟩,1)] (by decide) (by decide)

theorem prime4001 : Nat.Prime 4001 :=
  pratt 4001 3 [(⟨_,prime2⟩,5), (⟨_,prime5⟩,3)] (by decide) (by decide)

theorem prime109 : Nat.Prime 109 := by norm_num

theorem prime264871 : Nat.Prime 264871 :=
  pratt 264871 3 [(⟨_,prime2⟩,1), (⟨_,prime3⟩,5), (⟨_,prime5⟩,1), (⟨_,prime109⟩,1)] (by decide) (by decide)

theorem prime17 : Nat.Prime 17 := by norm_num

theorem prime107 : Nat.Prime 107 := by norm_num

theorem prime5587969 : Nat.Prime 5587969 :=
  pratt 5587969 11 [(⟨_,prime2⟩,10), (⟨_,prime3⟩,1), (⟨_,prime17⟩,1), (⟨_,prime107⟩,1)] (by decide) (by decide)

theorem prime751 : Nat.Prime 751 := by norm_num

theorem prime61018751 : Nat.Prime 61018751 :=
  pratt 61018751 17 [(⟨_,prime2⟩,1), (⟨_,prime5⟩,5), (⟨_,prime13⟩,1), (⟨_,prime751⟩,1)] (by decide) (by decide)

theorem prime89 : Nat.Prime 89 := by norm_num

theorem prime435308257 : Nat.Prime 435308257 :=
  pratt 435308257 7 [(⟨_,prime2⟩,5), (⟨_,prime3⟩,5), (⟨_,prime17⟩,1), (⟨_,prime37⟩,1), (⟨_,prime89⟩,1)] (by decide) (by decide)

theorem prime2306760751 : Nat.Prime 2306760751 :=
  pratt 2306760751 3 [(⟨_,prime2⟩,1), (⟨_,prime3⟩,2), (⟨_,prime5⟩,3), (⟨_,prime7⟩,5), (⟨_,prime61⟩,1)] (by decide) (by decide)

theorem prime19 : Nat.Prime 19 := by norm_num

theorem prime293 : Nat.Prime 293 := by norm_num

theorem prime100207 : Nat.Prime 100207 :=
  pratt 100207 3 [(⟨_,prime2⟩,1), (⟨_,prime3⟩,2), (⟨_,prime19⟩,1), (⟨_,prime293⟩,1)] (by decide) (by decide)

theorem prime277 : Nat.Prime 277 := by norm_num

theorem prime11 : Nat.Prime 11 := by norm_num

theorem prime131 : Nat.Prime 131 := by norm_num

theorem prime17293 : Nat.Prime 17293 :=
  pratt 17293 7 [(⟨_,prime2⟩,2), (⟨_,prime3⟩,1), (⟨_,prime11⟩,1), (⟨_,prime131⟩,1)] (by decide) (by decide)

theorem prime57481933 : Nat.Prime 57481933 :=
  pratt 57481933 2 [(⟨_,prime2⟩,2), (⟨_,prime3⟩,1), (⟨_,prime277⟩,1), (⟨_,prime17293⟩,1)] (by decide) (by decide)

theorem prime487 : Nat.Prime 487 := by norm_num

theorem prime1013 : Nat.Prime 1013 := by norm_num

theorem prime2027 : Nat.Prime 2027 :=
  pratt 2027 2 [(⟨_,prime2⟩,1), (⟨_,prime1013⟩,1)] (by decide) (by decide)

theorem prime268504529 : Nat.Prime 268504529 :=
  pratt 268504529 3 [(⟨_,prime2⟩,4), (⟨_,prime17⟩,1), (⟨_,prime487⟩,1), (⟨_,prime2027⟩,1)] (by decide) (by decide)

theorem prime5370090581 : Nat.Prime 5370090581 :=
  pratt 5370090581 2 [(⟨_,prime2⟩,2), (⟨_,prime5⟩,1), (⟨_,prime268504529⟩,1)] (by decide) (by decide)

theorem prime283 : Nat.Prime 283 := by norm_num

theorem prime14717 : Nat.Prime 14717 :=
  pratt 14717 2 [(⟨_,prime2⟩,2), (⟨_,prime13⟩,1), (⟨_,prime283⟩,1)] (by decide) (by decide)

theorem prime79 : Nat.Prime 79 := by norm_num

theorem prime138251 : Nat.Prime 138251 :=
  pratt 138251 2 [(⟨_,prime2⟩,1), (⟨_,prime5⟩,3), (⟨_,prime7⟩,1), (⟨_,prime79⟩,1)] (by decide) (by decide)

theorem prime183117597031 : Nat.Prime 183117597031 :=
  pratt 183117597031 6 [(⟨_,prime2⟩,1), (⟨_,prime3⟩,2), (⟨_,prime5⟩,1), (⟨_,prime14717⟩,1), (⟨_,prime138251⟩,1)] (by decide) (by decide)

theorem prime103 : Nat.Prime 103 := by norm_num

theorem prime4651 : Nat.Prime 4651 :=
  pratt 4651 3 [(⟨_,prime2⟩,1), (⟨_,prime3⟩,1), (⟨_,prime5⟩,2), (⟨_,prime31⟩,1)] (by decide) (by decide)

theorem prime47 : Nat.Prime 47 := by norm_num

theorem prime8179 : Nat.Prime 8179 :=
  pratt 8179 2 [(⟨_,prime2⟩,1), (⟨_,prime3⟩,1), (⟨_,prime29⟩,1), (⟨_,prime47⟩,1)] (by decide) (by decide)

theorem prime32717 : Nat.Prime 32717 :=
  pratt 32717 2 [(⟨_,prime2⟩,2), (⟨_,prime8179⟩,1)] (by decide) (by decide)

theorem prime3291367170211 : Nat.Prime 3291367170211 :=
  pratt 3291367170211 2 [(⟨_,prime2⟩,1), (⟨_,prime3⟩,1), (⟨_,prime5⟩,1), (⟨_,prime7⟩,1), (⟨_,prime103⟩,1), (⟨_,prime4651⟩,1), (⟨_,prime32717⟩,1)] (by decide) (by decide)

theorem prime2254121 : Nat.Prime 2254121 :=
  pratt 2254121 3 [(⟨_,prime2⟩,3), (⟨_,prime5⟩,1), (⟨_,prime11⟩,1), (⟨_,prime47⟩,1), (⟨_,prime109⟩,1)] (by decide) (by decide)

theorem prime18330511973 : Nat.Prime 18330511973 :=
  pratt 18330511973 2 [(⟨_,prime2⟩,2), (⟨_,prime19⟩,1), (⟨_,prime107⟩,1), (⟨_,prime2254121⟩,1)] (by decide) (by decide)

theorem prime37980820808057 : Nat.Prime 37980820808057 :=
  pratt 37980820808057 3 [(⟨_,prime2⟩,3), (⟨_,prime7⟩,1), (⟨_,prime37⟩,1), (⟨_,prime18330511973⟩,1)] (by decide) (by decide)

theorem prime173 : Nat.Prime 173 := by norm_num

theorem prime1601 : Nat.Prime 1601 := by norm_num

theorem prime3203 : Nat.Prime 3203 :=
  pratt 3203 2 [(⟨_,prime2⟩,1), (⟨_,prime1601⟩,1)] (by decide) (by decide)

theorem prime1197923 : Nat.Prime 1197923 :=
  pratt 1197923 2 [(⟨_,prime2⟩,1), (⟨_,prime11⟩,1), (⟨_,prime17⟩,1), (⟨_,prime3203⟩,1)] (by decide) (by decide)

theorem prime2395847 : Nat.Prime 2395847 :=
  pratt 2395847 5 [(⟨_,prime2⟩,1), (⟨_,prime1197923⟩,1)] (by decide) (by decide)

set_option maxRecDepth 5000 in
theorem prime316660573831753 : Nat.Prime 316660573831753 :=
  pratt 316660573831753 5 [(⟨_,prime2⟩,3), (⟨_,prime3⟩,6), (⟨_,prime131⟩,1), (⟨_,prime173⟩,1), (⟨_,prime2395847⟩,1)] (by decide) (by decide)

theorem prime12979 : Nat.Prime 12979 :=
  pratt 12979 2 [(⟨_,prime2⟩,1), (⟨_,prime3⟩,2), (⟨_,prime7⟩,1), (⟨_,prime103⟩,1)] (by decide) (by decide)

theorem prime830657 : Nat.Prime 830657 :=
  pratt 830657 3 [(⟨_,prime2⟩,6), (⟨_,prime12979⟩,1)] (by decide) (by decide)

theorem prime41532851 : Nat.Prime 41532851 :=
  pratt 41532851 2 [(⟨_,prime2⟩,1), (⟨_,prime5⟩,2), (⟨_,prime830657⟩,1)] (by decide) (by decide)

theorem prime43 : Nat.Prime 43 := by norm_num

theorem prime97 : Nat.Prime 97 := by norm_num

theorem prime1468193 : Nat.Prime 1468193 :=
  pratt 1468193 3 [(⟨_,prime2⟩,5), (⟨_,prime11⟩,1), (⟨_,prime43⟩,1), (⟨_,prime97⟩,1)] (by decide) (by decide)

theorem prime1879 : Nat.Prime 1879 := by norm_num

theorem prime101467 : Nat.Prime 101467 :=
  pratt 101467 2 [(⟨_,prime2⟩,1), (⟨_,prime3⟩,3), (⟨_,prime1879⟩,1)] (by decide) (by decide)

theorem prime893838834787 : Nat.Prime 893838834787 :=
  pratt 893838834787 3 [(⟨_,prime2⟩,1), (⟨_,prime3⟩,1), (⟨_,prime101467⟩,1), (⟨_,prime1468193⟩,1)] (by decide) (by decide)

theorem prime773 : Nat.Prime 773 := by norm_num

theorem prime32043943 : Nat.Prime 32043943 :=
  pratt 32043943 3 [(⟨_,prime2⟩,1), (⟨_,prime3⟩,2), (⟨_,prime7⟩,2), (⟨_,prime47⟩,1), (⟨_,prime773⟩,1)] (by decide) (by decide)

theorem prime53 : Nat.Prime 53 := by norm_num

theorem prime127 : Nat.Prime 127 := by norm_num

theorem prime13463 : Nat.Prime 13463 :=
  pratt 13463 5 [(⟨_,prime2⟩,1), (⟨_,prime53⟩,1), (⟨_,prime127⟩,1)] (by decide) (by decide)

theorem prime8966359 : Nat.Prime 8966359 :=
  pratt 8966359 6 [(⟨_,prime2⟩,1), (⟨_,prime3⟩,2), (⟨_,prime37⟩,1), (⟨_,prime13463⟩,1)] (by decide) (by decide)

set_option maxRecDepth 5000 in
theorem prime1149269986854149 : Nat.Prime 1149269986854149 :=
  pratt 1149269986854149 2 [(⟨_,prime2⟩,2), (⟨_,prime8966359⟩,1), (⟨_,prime32043943⟩,1)] (by decide) (by decide)

theorem prime631 : Nat.Prime 631 := by norm_num

theorem prime233 : Nat.Prime 233 := by norm_num

theorem prime281 : Nat.Prime 281 := by norm_num

theorem prime223 : Nat.Prime 223 := by norm_num

theorem prime2677 : Nat.Prime 2677 :=
  pratt 2677 2 [(⟨_,prime2⟩,2), (⟨_,prime3⟩,1), (⟨_,prime223⟩,1)] (by decide) (by decide)

theorem prime722791 : Nat.Prime 722791 :=
  pratt 722791 11 [(⟨_,prime2⟩,1), (⟨_,prime3⟩,3), (⟨_,prime5⟩,1), (⟨_,prime2677⟩,1)] (by decide) (by decide)

theorem prime3655876879 : Nat.Prime 3655876879 :=
  pratt 3655876879 6 [(⟨_,prime2⟩,1), (⟨_,prime3⟩,2), (⟨_,prime281⟩,1), (⟨_,prime722791⟩,1)] (by decide) (by decide)

theorem prime11925470379299 : Nat.Prime 11925470379299 :=
  pratt 11925470379299 6 [(⟨_,prime2⟩,1), (⟨_,prime7⟩,1), (⟨_,prime233⟩,1), (⟨_,prime3655876879⟩,1)] (by decide) (by decide)

theorem prime23850940758599 : Nat.Prime 23850940758599 :=
  pratt 23850940758599 11 [(⟨_,prime2⟩,1), (⟨_,prime11925470379299⟩,1)] (by decide) (by decide)

set_option maxRecDepth 5000 in
theorem prime300998872373519381 : Nat.Prime 300998872373519381 :=
  pratt 300998872373519381 2 [(⟨_,prime2⟩,2), (⟨_,prime5⟩,1), (⟨_,prime631⟩,1), (⟨_,prime23850940758599⟩,1)] (by decide) (by decide)

theorem prime239 : Nat.Prime 239 := by norm_num

theorem prime619 : Nat.Prime 619 := by norm_num

theorem prime523 : Nat.Prime 523 := by norm_num

theorem prime52301 : Nat.Prime 52301 :=
  pratt 52301 2 [(⟨_,prime2⟩,2), (⟨_,prime5⟩,2), (⟨_,prime523⟩,1)] (by decide) (by decide)

theorem prime125288614531 : Nat.Prime 125288614531 :=
  pratt 125288614531 2 [(⟨_,prime2⟩,1), (⟨_,prime3⟩,2), (⟨_,prime5⟩,1), (⟨_,prime43⟩,1), (⟨_,prime619⟩,1), (⟨_,prime52301⟩,1)] (by decide) (by decide)

theorem prime4510390123117 : Nat.Prime 4510390123117 :=
  pratt 4510390123117 2 [(⟨_,prime2⟩,2), (⟨_,prime3⟩,2), (⟨_,prime125288614531⟩,1)] (by decide) (by decide)

set_option maxRecDepth 5000 in
theorem prime21559664788499261 : Nat.Prime 21559664788499261 :=
  pratt 21559664788499261 2 [(⟨_,prime2⟩,2), (⟨_,prime5⟩,1), (⟨_,prime239⟩,1), (⟨_,prime4510390123117⟩,1)] (by decide) (by decide)

set_option maxRecDepth 5000 in
theorem prime28588115509550020087 : Nat.Prime 28588115509550020087 :=
  pratt 28588115509550020087 5 [(⟨_,prime2⟩,1), (⟨_,prime3⟩,1), (⟨_,prime13⟩,1), (⟨_,prime17⟩,1), (⟨_,prime21559664788499261⟩,1)] (by decide) (by decide)

theorem prime67 : Nat.Prime 67 := by norm_num

theorem prime359 : Nat.Prime 359 := by norm_num

theorem prime22259 : Nat.Prime 22259 :=
  pratt 22259 2 [(⟨_,prime2⟩,1), (⟨_,prime31⟩,1), (⟨_,prime359⟩,1)] (by decide) (by decide)

theorem prime176401 : Nat.Prime 176401 :=
  pratt 176401 23 [(⟨_,prime2⟩,4), (⟨_,prime3⟩,2), (⟨_,prime5⟩,2), (⟨_,prime7⟩,2)] (by decide) (by decide)

theorem prime59 : Nat.Prime 59 := by norm_num

theorem prime167 : Nat.Prime 167 := by norm_num

theorem prime59119 : Nat.Prime 59119 :=
  pratt 59119 3 [(⟨_,prime2⟩,1), (⟨_,prime3⟩,1), (⟨_,prime59⟩,1), (⟨_,prime167⟩,1)] (by decide) (by decide)

set_option maxRecDepth 5000 in
theorem prime2785576036250653 : Nat.Prime 2785576036250653 :=
  pratt 2785576036250653 2 [(⟨_,prime2⟩,2), (⟨_,prime3⟩,1), (⟨_,prime22259⟩,1), (⟨_,prime59119⟩,1), (⟨_,prime176401⟩,1)] (by decide) (by decide)

set_option maxRecDepth 5000 in
theorem prime1345628215831602944711 : Nat.Prime 1345628215831602944711 :=
  pratt 1345628215831602944711 7 [(⟨_,prime2⟩,1), (⟨_,prime5⟩,1), (⟨_,prime7⟩,1), (⟨_,prime67⟩,1), (⟨_,prime103⟩,1), (⟨_,prime2785576036250653⟩,1)] (by decide) (by decide)

theorem prime227 : Nat.Prime 227 := by norm_num

theorem prime46309 : Nat.Prime 46309 :=
  pratt 46309 2 [(⟨_,prime2⟩,2), (⟨_,prime3⟩,1), (⟨_,prime17⟩,1), (⟨_,prime227⟩,1)] (by decide) (by decide)

theorem prime73 : Nat.Prime 73 := by norm_num

theorem prime50006023 : Nat.Prime 50006023 :=
  pratt 50006023 5 [(⟨_,prime2⟩,1), (⟨_,prime3⟩,1), (⟨_,prime11⟩,1), (⟨_,prime73⟩,1), (⟨_,prime97⟩,1), (⟨_,prime107⟩,1)] (by decide) (by decide)

theorem prime1409 : Nat.Prime 1409 := by norm_num

theorem prime11273 : Nat.Prime 11273 :=
  pratt 11273 3 [(⟨_,prime2⟩,3), (⟨_,prime1409⟩,1)] (by decide) (by decide)

theorem prime157823 : Nat.Prime 157823 :=
  pratt 157823 5 [(⟨_,prime2⟩,1), (⟨_,prime7⟩,1), (⟨_,prime11273⟩,1)] (by decide) (by decide)

theorem prime2043807851 : Nat.Prime 2043807851 :=
  pratt 2043807851 2 [(⟨_,prime2⟩,1), (⟨_,prime5⟩,2), (⟨_,prime7⟩,1), (⟨_,prime37⟩,1), (⟨_,prime157823⟩,1)] (by decide) (by decide)

set_option maxRecDepth 5000 in
theorem prime37863239565269044072457 : Nat.Prime 37863239565269044072457 :=
  pratt 37863239565269044072457 3 [(⟨_,prime2⟩,3), (⟨_,prime46309⟩,1), (⟨_,prime50006023⟩,1), (⟨_,prime2043807851⟩,1)] (by decide) (by decide)

theorem prime307 : Nat.Prime 307 := by norm_num

theorem prime23 : Nat.Prime 23 := by norm_num

theorem prime30391 : Nat.Prime 30391 :=
  pratt 30391 3 [(⟨_,prime2⟩,1), (⟨_,prime3⟩,1), (⟨_,prime5⟩,1), (⟨_,prime1013⟩,1)] (by decide) (by decide)

theorem prime218085817 : Nat.Prime 218085817 :=
  pratt 218085817 5 [(⟨_,prime2⟩,3), (⟨_,prime3⟩,1), (⟨_,prime13⟩,1), (⟨_,prime23⟩,1), (⟨_,prime30391⟩,1)] (by decide) (by decide)

theorem prime1063 : Nat.Prime 1063 := by norm_num

theorem prime446461 : Nat.Prime 446461 :=
  pratt 446461 2 [(⟨_,prime2⟩,2), (⟨_,prime3⟩,1), (⟨_,prime5⟩,1), (⟨_,prime7⟩,1), (⟨_,prime1063⟩,1)] (by decide) (by decide)

theorem prime16072597 : Nat.Prime 16072597 :=
  pratt 16072597 2 [(⟨_,prime2⟩,2), (⟨_,prime3⟩,2), (⟨_,prime446461⟩,1)] (by decide) (by decide)

theorem prime149153700161 : Nat.Prime 149153700161 :=
  pratt 149153700161 3 [(⟨_,prime2⟩,6), (⟨_,prime5⟩,1), (⟨_,prime29⟩,1), (⟨_,prime16072597⟩,1)] (by decide) (by decide)

set_option maxRecDepth 5000 in
theorem prime719005688162114974333849 : Nat.Prime 719005688162114974333849 :=
  pratt 719005688162114974333849 13 [(⟨_,prime2⟩,3), (⟨_,prime3⟩,2), (⟨_,prime307⟩,1), (⟨_,prime218085817⟩,1), (⟨_,prime149153700161⟩,1)] (by decide) (by decide)

theorem prime101 : Nat.Prime 101 := by norm_num

theorem prime331 : Nat.Prime 331 := by norm_num

theorem prime761 : Nat.Prime 761 := by norm_num

theorem prime4567 : Nat.Prime 4567 :=
  pratt 4567 3 [(⟨_,prime2⟩,1), (⟨_,prime3⟩,1), (⟨_,prime761⟩,1)] (by decide) (by decide)

theorem prime447045215857 : Nat.Prime 447045215857 :=
  pratt 447045215857 5 [(⟨_,prime2⟩,4), (⟨_,prime3⟩,1), (⟨_,prime61⟩,1), (⟨_,prime101⟩,1), (⟨_,prime331⟩,1), (⟨_,prime4567⟩,1)] (by decide) (by decide)

theorem prime601 : Nat.Prime 601 := by norm_num

theorem prime3607 : Nat.Prime 3607 :=
  pratt 3607 5 [(⟨_,prime2⟩,1), (⟨_,prime3⟩,1), (⟨_,prime601⟩,1)] (by decide) (by decide)

theorem prime181 : Nat.Prime 181 := by norm_num

theorem prime1759 : Nat.Prime 1759 := by norm_num

theorem prime96787217 : Nat.Prime 96787217 :=
  pratt 96787217 3 [(⟨_,prime2⟩,4), (⟨_,prime19⟩,1), (⟨_,prime181⟩,1), (⟨_,prime1759⟩,1)] (by decide) (by decide)

theorem prime9485147267 : Nat.Prime 9485147267 :=
  pratt 9485147267 2 [(⟨_,prime2⟩,1), (⟨_,prime7⟩,2), (⟨_,prime96787217⟩,1)] (by decide) (by decide)

set_option maxRecDepth 5000 in
theorem prime1851193010400469453 : Nat.Prime 1851193010400469453 :=
  pratt 1851193010400469453 2 [(⟨_,prime2⟩,2), (⟨_,prime3⟩,4), (⟨_,prime167⟩,1), (⟨_,prime3607⟩,1), (⟨_,prime9485147267⟩,1)] (by decide) (by decide)

theorem prime71 : Nat.Prime 71 := by norm_num

theorem prime8237 : Nat.Prime 8237 :=
  pratt 8237 2 [(⟨_,prime2⟩,2), (⟨_,prime29⟩,1), (⟨_,prime71⟩,1)] (by decide) (by decide)

theorem prime1459 : Nat.Prime 1459 := by norm_num

theorem prime1549459 : Nat.Prime 1549459 :=
  pratt 1549459 2 [(⟨_,prime2⟩,1), (⟨_,prime3⟩,2), (⟨_,prime59⟩,1), (⟨_,prime1459⟩,1)] (by decide) (by decide)

theorem prime263 : Nat.Prime 263 := by norm_num

theorem prime574393 : Nat.Prime 574393 :=
  pratt 574393 5 [(⟨_,prime2⟩,3), (⟨_,prime3⟩,1), (⟨_,prime7⟩,1), (⟨_,prime13⟩,1), (⟨_,prime263⟩,1)] (by decide) (by decide)

set_option maxRecDepth 5000 in
theorem prime95627998214513466021121 : Nat.Prime 95627998214513466021121 :=
  pratt 95627998214513466021121 11 [(⟨_,prime2⟩,8), (⟨_,prime3⟩,1), (⟨_,prime5⟩,1), (⟨_,prime43⟩,1), (⟨_,prime79⟩,1), (⟨_,prime8237⟩,1), (⟨_,prime574393⟩,1), (⟨_,prime1549459⟩,1)] (by decide) (by decide)

theorem prime2113 : Nat.Prime 2113 :=
  pratt 2113 5 [(⟨_,prime2⟩,6), (⟨_,prime3⟩,1), (⟨_,prime11⟩,1)] (by decide) (by decide)

theorem prime25357 : Nat.Prime 25357 :=
  pratt 25357 2 [(⟨_,prime2⟩,2), (⟨_,prime3⟩,1), (⟨_,prime2113⟩,1)] (by decide) (by decide)

theorem prime456427 : Nat.Prime 456427 :=
  pratt 456427 2 [(⟨_,prime2⟩,1), (⟨_,prime3⟩,2), (⟨_,prime25357⟩,1)] (by decide) (by decide)

theorem prime241 : Nat.Prime 241 := by norm_num

theorem prime2411 : Nat.Prime 2411 :=
  pratt 2411 6 [(⟨_,prime2⟩,1), (⟨_,prime5⟩,1), (⟨_,prime241⟩,1)] (by decide) (by decide)

theorem prime1453 : Nat.Prime 1453 := by norm_num

theorem prime3137 : Nat.Prime 3137 :=
  pratt 3137 3 [(⟨_,prime2⟩,6), (⟨_,prime7⟩,2)] (by decide) (by decide)

theorem prime300832027 : Nat.Prime 300832027 :=
  pratt 300832027 2 [(⟨_,prime2⟩,1), (⟨_,prime3⟩,1), (⟨_,prime11⟩,1), (⟨_,prime1453⟩,1), (⟨_,prime3137⟩,1)] (by decide) (by decide)

theorem prime9024960811 : Nat.Prime 9024960811 :=
  pratt 9024960811 3 [(⟨_,prime2⟩,1), (⟨_,prime3⟩,1), (⟨_,prime5⟩,1), (⟨_,prime300832027⟩,1)] (by decide) (by decide)

theorem prime43518361030643 : Nat.Prime 43518361030643 :=
  pratt 43518361030643 2 [(⟨_,prime2⟩,1), (⟨_,prime2411⟩,1), (⟨_,prime9024960811⟩,1)] (by decide) (by decide)

set_option maxRecDepth 5000 in
theorem prime117191434323786426109901 : Nat.Prime 117191434323786426109901 :=
  pratt 117191434323786426109901 2 [(⟨_,prime2⟩,2), (⟨_,prime5⟩,2), (⟨_,prime59⟩,1), (⟨_,prime456427⟩,1), (⟨_,prime43518361030643⟩,1)] (by decide) (by decide)

set_option maxRecDepth 5000 in
theorem prime439467878714199097912128751 : Nat.Prime 439467878714199097912128751 :=
  pratt 439467878714199097912128751 3 [(⟨_,prime2⟩,1), (⟨_,prime3⟩,1), (⟨_,prime5⟩,4), (⟨_,prime117191434323786426109901⟩,1)] (by decide) (by decide)

theorem prime313 : Nat.Prime 313 := by norm_num

theorem prime683 : Nat.Prime 683 := by norm_num

theorem prime139 : Nat.Prime 139 := by norm_num

theorem prime93131 : Nat.Prime 93131 :=
  pratt 93131 6 [(⟨_,prime2⟩,1), (⟨_,prime5⟩,1), (⟨_,prime67⟩,1), (⟨_,prime139⟩,1)] (by decide) (by decide)

theorem prime163 : Nat.Prime 163 := by norm_num

theorem prime23473 : Nat.Prime 23473 :=
  pratt 23473 5 [(⟨_,prime2⟩,4), (⟨_,prime3⟩,2), (⟨_,prime163⟩,1)] (by decide) (by decide)

theorem prime93893 : Nat.Prime 93893 :=
  pratt 93893 2 [(⟨_,prime2⟩,2), (⟨_,prime23473⟩,1)] (by decide) (by decide)

theorem prime187787 : Nat.Prime 187787 :=
  pratt 187787 2 [(⟨_,prime2⟩,1), (⟨_,prime93893⟩,1)] (by decide) (by decide)

theorem prime71669065915507 : Nat.Prime 71669065915507 :=
  pratt 71669065915507 2 [(⟨_,prime2⟩,1), (⟨_,prime3⟩,1), (⟨_,prime683⟩,1), (⟨_,prime93131⟩,1), (⟨_,prime187787⟩,1)] (by decide) (by decide)

set_option maxRecDepth 5000 in
theorem prime7596920987043743 : Nat.Prime 7596920987043743 :=
  pratt 7596920987043743 5 [(⟨_,prime2⟩,1), (⟨_,prime53⟩,1), (⟨_,prime71669065915507⟩,1)] (by decide) (by decide)

set_option maxRecDepth 5000 in
theorem prime12763966796381544801451 : Nat.Prime 12763966796381544801451 :=
  pratt 12763966796381544801451 7 [(⟨_,prime2⟩,1), (⟨_,prime3⟩,1), (⟨_,prime5⟩,2), (⟨_,prime23⟩,1), (⟨_,prime487⟩,1), (⟨_,prime7596920987043743⟩,1)] (by decide) (by decide)

set_option maxRecDepth 5000 in
theorem prime153167601556578537617413 : Nat.Prime 153167601556578537617413 :=
  pratt 153167601556578537617413 2 [(⟨_,prime2⟩,2), (⟨_,prime3⟩,1), (⟨_,prime12763966796381544801451⟩,1)] (by decide) (by decide)

set_option maxRecDepth 5000 in
theorem prime434924918653560794391998440369 : Nat.Prime 434924918653560794391998440369 :=
  pratt 434924918653560794391998440369 19 [(⟨_,prime2⟩,4), (⟨_,prime3⟩,4), (⟨_,prime7⟩,1), (⟨_,prime313⟩,1), (⟨_,prime153167601556578537617413⟩,1)] (by decide) (by decide)

theorem prime193 : Nat.Prime 193 := by norm_num

theorem prime257 : Nat.Prime 257 := by norm_num

theorem prime297607 : Nat.Prime 297607 :=
  pratt 297607 6 [(⟨_,prime2⟩,1), (⟨_,prime3⟩,1), (⟨_,prime193⟩,1), (⟨_,prime257⟩,1)] (by decide) (by decide)

theorem prime137 : Nat.Prime 137 := by norm_num

theorem prime2399 : Nat.Prime 2399 :=
  pratt 2399 11 [(⟨_,prime2⟩,1), (⟨_,prime11⟩,1), (⟨_,prime109⟩,1)] (by decide) (by decide)

theorem prime406227469 : Nat.Prime 406227469 :=
  pratt 406227469 2 [(⟨_,prime2⟩,2), (⟨_,prime3⟩,1), (⟨_,prime103⟩,1), (⟨_,prime137⟩,1), (⟨_,prime2399⟩,1)] (by decide) (by decide)

theorem prime1973 : Nat.Prime 1973 := by norm_num

theorem prime41 : Nat.Prime 41 := by norm_num

theorem prime18041 : Nat.Prime 18041 :=
  pratt 18041 3 [(⟨_,prime2⟩,3), (⟨_,prime5⟩,1), (⟨_,prime11⟩,1), (⟨_,prime41⟩,1)] (by decide) (by decide)

theorem prime1922124223 : Nat.Prime 1922124223 :=
  pratt 1922124223 5 [(⟨_,prime2⟩,1), (⟨_,prime3⟩,3), (⟨_,prime1973⟩,1), (⟨_,prime18041⟩,1)] (by decide) (by decide)

set_option maxRecDepth 5000 in
theorem prime8681152960010817484267 : Nat.Prime 8681152960010817484267 :=
  pratt 8681152960010817484267 3 [(⟨_,prime2⟩,1), (⟨_,prime3⟩,1), (⟨_,prime17⟩,1), (⟨_,prime109⟩,1), (⟨_,prime406227469⟩,1), (⟨_,prime1922124223⟩,1)] (by decide) (by decide)

set_option maxRecDepth 5000 in
theorem prime148875746530003785625335312352057 : Nat.Prime 148875746530003785625335312352057 :=
  pratt 148875746530003785625335312352057 5 [(⟨_,prime2⟩,3), (⟨_,prime3⟩,1), (⟨_,prime7⟩,4), (⟨_,prime297607⟩,1), (⟨_,prime8681152960010817484267⟩,1)] (by decide) (by decide)

theorem prime1077301 : Nat.Prime 1077301 :=
  pratt 1077301 10 [(⟨_,prime2⟩,2), (⟨_,prime3⟩,4), (⟨_,prime5⟩,2), (⟨_,prime7⟩,1), (⟨_,prime19⟩,1)] (by decide) (by decide)

theorem prime6263 : Nat.Prime 6263 :=
  pratt 6263 5 [(⟨_,prime2⟩,1), (⟨_,prime31⟩,1), (⟨_,prime101⟩,1)] (by decide) (by decide)

theorem prime12527 : Nat.Prime 12527 :=
  pratt 12527 5 [(⟨_,prime2⟩,1), (⟨_,prime6263⟩,1)] (by decide) (by decide)

theorem prime547 : Nat.Prime 547 := by norm_num

theorem prime5471 : Nat.Prime 5471 :=
  pratt 5471 7 [(⟨_,prime2⟩,1), (⟨_,prime5⟩,1), (⟨_,prime547⟩,1)] (by decide) (by decide)

theorem prime7714111 : Nat.Prime 7714111 :=
  pratt 7714111 3 [(⟨_,prime2⟩,1), (⟨_,prime3⟩,1), (⟨_,prime5⟩,1), (⟨_,prime47⟩,1), (⟨_,prime5471⟩,1)] (by decide) (by decide)

theorem prime92569333 : Nat.Prime 92569333 :=
  pratt 92569333 5 [(⟨_,prime2⟩,2), (⟨_,prime3⟩,1), (⟨_,prime7714111⟩,1)] (by decide) (by decide)

set_option maxRecDepth 5000 in
theorem prime132156571229716801 : Nat.Prime 132156571229716801 :=
  pratt 132156571229716801 17 [(⟨_,prime2⟩,6), (⟨_,prime3⟩,1), (⟨_,prime5⟩,2), (⟨_,prime13⟩,1), (⟨_,prime137⟩,1), (⟨_,prime167⟩,1), (⟨_,prime92569333⟩,1)] (by decide) (by decide)

set_option maxRecDepth 5000 in
theorem prime589367030934899802341213 : Nat.Prime 589367030934899802341213 :=
  pratt 589367030934899802341213 2 [(⟨_,prime2⟩,2), (⟨_,prime89⟩,1), (⟨_,prime12527⟩,1), (⟨_,prime132156571229716801⟩,1)] (by decide) (by decide)

set_option maxRecDepth 5000 in
theorem prime23405900702264469207686840135749633 : Nat.Prime 23405900702264469207686840135749633 :=
  pratt 23405900702264469207686840135749633 5 [(⟨_,prime2⟩,12), (⟨_,prime3⟩,2), (⟨_,prime1077301⟩,1), (⟨_,prime589367030934899802341213⟩,1)] (by decide) (by decide)

theorem prime673 : Nat.Prime 673 := by norm_num

theorem prime2689 : Nat.Prime 2689 :=
  pratt 2689 19 [(⟨_,prime2⟩,7), (⟨_,prime3⟩,1), (⟨_,prime7⟩,1)] (by decide) (by decide)

theorem prime4092659 : Nat.Prime 4092659 :=
  pratt 4092659 2 [(⟨_,prime2⟩,1), (⟨_,prime761⟩,1), (⟨_,prime2689⟩,1)] (by decide) (by decide)

theorem prime1211918183081 : Nat.Prime 1211918183081 :=
  pratt 1211918183081 3 [(⟨_,prime2⟩,3), (⟨_,prime5⟩,1), (⟨_,prime11⟩,1), (⟨_,prime673⟩,1), (⟨_,prime4092659⟩,1)] (by decide) (by decide)

theorem prime149 : Nat.Prime 149 := by norm_num

theorem prime2087 : Nat.Prime 2087 :=
  pratt 2087 5 [(⟨_,prime2⟩,1), (⟨_,prime7⟩,1), (⟨_,prime149⟩,1)] (by decide) (by decide)

theorem prime2069 : Nat.Prime 2069 :=
  pratt 2069 2 [(⟨_,prime2⟩,2), (⟨_,prime11⟩,1), (⟨_,prime47⟩,1)] (by decide) (by decide)

theorem prime16553 : Nat.Prime 16553 :=
  pratt 16553 3 [(⟨_,prime2⟩,3), (⟨_,prime2069⟩,1)] (by decide) (by decide)

theorem prime893863 : Nat.Prime 893863 :=
  pratt 893863 5 [(⟨_,prime2⟩,1), (⟨_,prime3⟩,3), (⟨_,prime16553⟩,1)] (by decide) (by decide)

set_option maxRecDepth 5000 in
theorem prime622096837203557 : Nat.Prime 622096837203557 :=
  pratt 622096837203557 2 [(⟨_,prime2⟩,2), (⟨_,prime11⟩,2), (⟨_,prime13⟩,1), (⟨_,prime53⟩,1), (⟨_,prime2087⟩,1), (⟨_,prime893863⟩,1)] (by decide) (by decide)

set_option maxRecDepth 5000 in
theorem prime18094331247460114665370058809 : Nat.Prime 18094331247460114665370058809 :=
  pratt 18094331247460114665370058809 17 [(⟨_,prime2⟩,3), (⟨_,prime3⟩,1), (⟨_,prime1211918183081⟩,1), (⟨_,prime622096837203557⟩,1)] (by decide) (by decide)

set_option maxRecDepth 5000 in
theorem prime1628489812271410319883305292811 : Nat.Prime 1628489812271410319883305292811 :=
  pratt 1628489812271410319883305292811 2 [(⟨_,prime2⟩,1), (⟨_,prime3⟩,2), (⟨_,prime5⟩,1), (⟨_,prime18094331247460114665370058809⟩,1)] (by decide) (by decide)

set_option maxRecDepth 5000 in
theorem prime2030059115079417390663329544965264491 : Nat.Prime 2030059115079417390663329544965264491 :=
  pratt 2030059115079417390663329544965264491 2 [(⟨_,prime2⟩,1), (⟨_,prime3⟩,8), (⟨_,prime5⟩,1), (⟨_,prime19⟩,1), (⟨_,prime1628489812271410319883305292811⟩,1)] (by decide) (by decide)

theorem prime8929 : Nat.Prime 8929 :=
  pratt 8929 11 [(⟨_,prime2⟩,5), (⟨_,prime3⟩,2), (⟨_,prime31⟩,1)] (by decide) (by decide)

theorem prime160723 : Nat.Prime 160723 :=
  pratt 160723 2 [(⟨_,prime2⟩,1), (⟨_,prime3⟩,2), (⟨_,prime8929⟩,1)] (by decide) (by decide)

theorem prime7039 : Nat.Prime 7039 :=
  pratt 7039 3 [(⟨_,prime2⟩,1), (⟨_,prime3⟩,2), (⟨_,prime17⟩,1), (⟨_,prime23⟩,1)] (by decide) (by decide)

theorem prime616644557 : Nat.Prime 616644557 :=
  pratt 616644557 2 [(⟨_,prime2⟩,2), (⟨_,prime11⟩,2), (⟨_,prime181⟩,1), (⟨_,prime7039⟩,1)] (by decide) (by decide)

theorem prime8633023799 : Nat.Prime 8633023799 :=
  pratt 8633023799 7 [(⟨_,prime2⟩,1), (⟨_,prime7⟩,1), (⟨_,prime616644557⟩,1)] (by decide) (by decide)

theorem prime725173999117 : Nat.Prime 725173999117 :=
  pratt 725173999117 11 [(⟨_,prime2⟩,2), (⟨_,prime3⟩,1), (⟨_,prime7⟩,1), (⟨_,prime8633023799⟩,1)] (by decide) (by decide)

theorem prime22189 : Nat.Prime 22189 :=
  pratt 22189 2 [(⟨_,prime2⟩,2), (⟨_,prime3⟩,1), (⟨_,prime43⟩,2)] (by decide) (by decide)

theorem prime5280983 : Nat.Prime 5280983 :=
  pratt 5280983 5 [(⟨_,prime2⟩,1), (⟨_,prime7⟩,1), (⟨_,prime17⟩,1), (⟨_,prime22189⟩,1)] (by decide) (by decide)

theorem prime263732291021 : Nat.Prime 263732291021 :=
  pratt 263732291021 2 [(⟨_,prime2⟩,2), (⟨_,prime5⟩,1), (⟨_,prime11⟩,1), (⟨_,prime227⟩,1), (⟨_,prime5280983⟩,1)] (by decide) (by decide)

theorem prime4747181238379 : Nat.Prime 4747181238379 :=
  pratt 4747181238379 3 [(⟨_,prime2⟩,1), (⟨_,prime3⟩,2), (⟨_,prime263732291021⟩,1)] (by decide) (by decide)

set_option maxRecDepth 5000 in
theorem prime110100000010101111110001010011001110001 : Nat.Prime 110100000010101111110001010011001110001 :=
  pratt 110100000010101111110001010011001110001 17 [(⟨_,prime2⟩,4), (⟨_,prime3⟩,3), (⟨_,prime5⟩,4), (⟨_,prime11⟩,1), (⟨_,prime67⟩,1), (⟨_,prime160723⟩,1), (⟨_,prime725173999117⟩,1), (⟨_,prime4747181238379⟩,1)] (by decide) (by decide)

set_option maxRecDepth 5000 in
theorem patterns_six_to_ten : ∀ n : ℕ, 6 ≤ n → n ≤ 10 →
    ∃ p : ℕ, (∀ b : Fin (n+1), 2 ≤ b.val → (baseVal p b.val).Prime) ∧
      ¬ (baseVal p (n+1)).Prime := by
  intro n lo hi
  interval_cases n
  · refine ⟨28649, ?_, ?_⟩
    · intro b hb
      fin_cases b
      · norm_num at hb
      · norm_num at hb
      · exact prime28649
      · exact prime6642919
      · exact prime341136449
      · exact prime7385253251
      · exact prime91860213241
    · change ¬ Nat.Prime 777418961999
      exact Nat.not_prime_of_dvd_of_lt (m := 113) (by decide) (by decide) (by decide)
  · refine ⟨4001, ?_, ?_⟩
    · intro b hb
      fin_cases b
      · norm_num at hb
      · norm_num at hb
      · exact prime4001
      · exact prime264871
      · exact prime5587969
      · exact prime61018751
      · exact prime435308257
      · exact prime2306760751
    · change ¬ Nat.Prime 9816801281
      exact Nat.not_prime_of_dvd_of_lt (m := 7) (by decide) (by decide) (by decide)
  · refine ⟨100207, ?_, ?_⟩
    · intro b hb
      fin_cases b
      · norm_num at hb
      · norm_num at hb
      · exact prime100207
      · exact prime57481933
      · exact prime5370090581
      · exact prime183117597031
      · exact prime3291367170211
      · exact prime37980820808057
      · exact prime316660573831753
    · change ¬ Nat.Prime 2058915238789411
      exact Nat.not_prime_of_dvd_of_lt (m := 55639) (by decide) (by decide) (by decide)
  · refine ⟨41532851, ?_, ?_⟩
    · intro b hb
      fin_cases b
      · norm_num at hb
      · norm_num at hb
      · exact prime41532851
      · exact prime893838834787
      · exact prime1149269986854149
      · exact prime300998872373519381
      · exact prime28588115509550020087
      · exact prime1345628215831602944711
      · exact prime37863239565269044072457
      · exact prime719005688162114974333849
    · change ¬ Nat.Prime 10011110011011110110110011
      exact Nat.not_prime_of_dvd_of_lt (m := 61) (by decide) (by decide) (by decide)
  · refine ⟨447045215857, ?_, ?_⟩
    · intro b hb
      fin_cases b
      · norm_num at hb
      · norm_num at hb
      · exact prime447045215857
      · exact prime1851193010400469453
      · exact prime95627998214513466021121
      · exact prime439467878714199097912128751
      · exact prime434924918653560794391998440369
      · exact prime148875746530003785625335312352057
      · exact prime23405900702264469207686840135749633
      · exact prime2030059115079417390663329544965264491
      · exact prime110100000010101111110001010011001110001
    · change ¬ Nat.Prime 4083284074169147801154047447679175052869
      exact Nat.not_prime_of_dvd_of_lt (m := 59) (by decide) (by decide) (by decide)

set_option maxRecDepth 10000 in
theorem main : H1 → H2 → OMA.R_oeis_a374264_R1.H1 := by
  intro early late n top bottom
  by_cases small : n ≤ 5
  · interval_cases n
    · apply index_of_pattern 2 3 (by decide)
      · intro b hb
        fin_cases b
        · norm_num at hb
        · norm_num at hb
        · change Nat.Prime 3; norm_num
      · change ¬ Nat.Prime 4; norm_num
    · apply index_of_pattern 3 2 (by decide)
      · intro b hb
        fin_cases b
        · norm_num at hb
        · norm_num at hb
        · change Nat.Prime 2; norm_num
        · change Nat.Prime 3; norm_num
      · change ¬ Nat.Prime 4; norm_num
    · apply index_of_pattern 4 47 (by decide)
      · intro b hb
        fin_cases b
        · norm_num at hb
        · norm_num at hb
        · change Nat.Prime 47; norm_num
        · change Nat.Prime 283; norm_num
        · change Nat.Prime 1109; norm_num
      · change ¬ Nat.Prime 3281; norm_num
    · apply index_of_pattern 5 151 (by decide)
      · intro b hb
        fin_cases b
        · norm_num at hb
        · norm_num at hb
        · change Nat.Prime 151; norm_num
        · change Nat.Prime 2281; norm_num
        · change Nat.Prime 16661; norm_num
        · change Nat.Prime 78781; norm_num
      · change ¬ Nat.Prime 281275; norm_num
  by_cases firstTen : n ≤ 10
  · obtain ⟨p,good,bad⟩ := patterns_six_to_ten n (by omega) firstTen
    exact index_of_pattern n p bottom good bad
  obtain ⟨p,good,bad⟩ := (if h : n ≤ 50 then early n (by omega) h else late n (by omega) top)
  exact index_of_pattern n p bottom good bad

end OMA.R_oeis_a374264_R1_H1_R1
