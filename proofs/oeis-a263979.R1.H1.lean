import OMAReductions.R_oeis_a263979_R1

namespace GaussianSquares


private theorem binary_power {M : Type*} [Monoid M] (n : ℕ) (a : M) :
    npowBinRec n a = a ^ n := by
  induction n with
  | zero => simp [npowBinRec_zero]
  | succ n ih => rw [npowBinRec_succ, ih, pow_succ]

/-- A Lucas witness, complete prime-power factorization of p−1 and modular
order checks imply primality. The modular powers use repeated squaring. -/
private theorem pratt (p w : ℕ) (f : List ({q : ℕ // q.Prime} × ℕ))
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

private theorem prime2 : Nat.Prime 2 := by norm_num
private theorem prime3 : Nat.Prime 3 := by norm_num
private theorem prime5 : Nat.Prime 5 := by norm_num
private theorem prime7 : Nat.Prime 7 := by norm_num
private theorem prime11 : Nat.Prime 11 := by norm_num
private theorem prime13 : Nat.Prime 13 := by norm_num
private theorem prime17 : Nat.Prime 17 := by norm_num
private theorem prime19 : Nat.Prime 19 := by norm_num
private theorem prime23 : Nat.Prime 23 := by norm_num
private theorem prime29 : Nat.Prime 29 := by norm_num
private theorem prime31 : Nat.Prime 31 := by norm_num
private theorem prime37 : Nat.Prime 37 := by norm_num
private theorem prime41 : Nat.Prime 41 := by norm_num
private theorem prime43 : Nat.Prime 43 := by norm_num
private theorem prime47 : Nat.Prime 47 := by norm_num
private theorem prime53 : Nat.Prime 53 := by norm_num
private theorem prime59 : Nat.Prime 59 := by norm_num
private theorem prime61 : Nat.Prime 61 := by norm_num
private theorem prime67 : Nat.Prime 67 := by norm_num
private theorem prime71 : Nat.Prime 71 := by norm_num
private theorem prime73 : Nat.Prime 73 := by norm_num
private theorem prime79 : Nat.Prime 79 := by norm_num
private theorem prime83 : Nat.Prime 83 := by norm_num
private theorem prime89 : Nat.Prime 89 := by norm_num
private theorem prime97 : Nat.Prime 97 := by norm_num
private theorem prime101 : Nat.Prime 101 := by norm_num
private theorem prime103 : Nat.Prime 103 := by norm_num
private theorem prime107 : Nat.Prime 107 := by norm_num
private theorem prime109 : Nat.Prime 109 := by norm_num
private theorem prime113 : Nat.Prime 113 := by norm_num
private theorem prime127 : Nat.Prime 127 := by norm_num
private theorem prime131 : Nat.Prime 131 := by norm_num
private theorem prime149 : Nat.Prime 149 := by norm_num
private theorem prime151 : Nat.Prime 151 := by norm_num
private theorem prime157 : Nat.Prime 157 := by norm_num
private theorem prime163 : Nat.Prime 163 := by norm_num
private theorem prime167 : Nat.Prime 167 := by norm_num
private theorem prime173 : Nat.Prime 173 := by norm_num
private theorem prime179 : Nat.Prime 179 := by norm_num
private theorem prime191 : Nat.Prime 191 := by norm_num
private theorem prime193 : Nat.Prime 193 := by norm_num
private theorem prime197 : Nat.Prime 197 := by norm_num
private theorem prime199 : Nat.Prime 199 := by norm_num
private theorem prime211 : Nat.Prime 211 := by norm_num
private theorem prime233 : Nat.Prime 233 := by norm_num
private theorem prime239 : Nat.Prime 239 := by norm_num
private theorem prime241 : Nat.Prime 241 := by norm_num
private theorem prime251 : Nat.Prime 251 := by norm_num
private theorem prime269 : Nat.Prime 269 := by norm_num
private theorem prime271 : Nat.Prime 271 := by norm_num
private theorem prime277 : Nat.Prime 277 := by norm_num
private theorem prime281 : Nat.Prime 281 := by norm_num
private theorem prime283 : Nat.Prime 283 := by norm_num
private theorem prime307 : Nat.Prime 307 := by norm_num
private theorem prime313 : Nat.Prime 313 := by norm_num
private theorem prime317 : Nat.Prime 317 := by norm_num
private theorem prime331 : Nat.Prime 331 := by norm_num
private theorem prime347 : Nat.Prime 347 := by norm_num
private theorem prime349 : Nat.Prime 349 := by norm_num
private theorem prime359 : Nat.Prime 359 := by norm_num
private theorem prime373 : Nat.Prime 373 := by norm_num
private theorem prime389 : Nat.Prime 389 := by norm_num
private theorem prime397 : Nat.Prime 397 := by norm_num
private theorem prime401 : Nat.Prime 401 := by norm_num
private theorem prime409 : Nat.Prime 409 := by norm_num
private theorem prime421 : Nat.Prime 421 := by norm_num
private theorem prime431 : Nat.Prime 431 := by norm_num
private theorem prime443 : Nat.Prime 443 := by norm_num
private theorem prime461 : Nat.Prime 461 := by norm_num
private theorem prime463 : Nat.Prime 463 := by norm_num
private theorem prime487 : Nat.Prime 487 := by norm_num
private theorem prime491 : Nat.Prime 491 := by norm_num
private theorem prime503 : Nat.Prime 503 := by norm_num
private theorem prime547 : Nat.Prime 547 := by norm_num
private theorem prime557 : Nat.Prime 557 := by norm_num
private theorem prime571 : Nat.Prime 571 := by norm_num
private theorem prime577 : Nat.Prime 577 := by norm_num
private theorem prime587 : Nat.Prime 587 := by norm_num
private theorem prime593 : Nat.Prime 593 := by norm_num
private theorem prime631 : Nat.Prime 631 := by norm_num
private theorem prime653 : Nat.Prime 653 := by norm_num
private theorem prime733 : Nat.Prime 733 := by norm_num
private theorem prime739 : Nat.Prime 739 := by norm_num
private theorem prime743 : Nat.Prime 743 := by norm_num
private theorem prime751 : Nat.Prime 751 := by norm_num
private theorem prime757 : Nat.Prime 757 := by norm_num
private theorem prime761 : Nat.Prime 761 := by norm_num
private theorem prime809 : Nat.Prime 809 := by norm_num
private theorem prime821 : Nat.Prime 821 := by norm_num
private theorem prime829 : Nat.Prime 829 := by norm_num
private theorem prime839 : Nat.Prime 839 := by norm_num
private theorem prime877 : Nat.Prime 877 := by norm_num
private theorem prime883 : Nat.Prime 883 := by norm_num
private theorem prime911 : Nat.Prime 911 := by norm_num
private theorem prime929 : Nat.Prime 929 := by norm_num
private theorem prime937 : Nat.Prime 937 := by norm_num
private theorem prime953 : Nat.Prime 953 := by norm_num
private theorem prime983 : Nat.Prime 983 := by norm_num

private theorem prime1031 : Nat.Prime 1031 := by norm_num
private theorem prime1049 : Nat.Prime 1049 := by norm_num
private theorem prime1123 : Nat.Prime 1123 := by norm_num
private theorem prime1163 : Nat.Prime 1163 := by norm_num
private theorem prime1217 : Nat.Prime 1217 := by norm_num
private theorem prime1223 : Nat.Prime 1223 := by norm_num
private theorem prime1237 : Nat.Prime 1237 := by norm_num
private theorem prime1279 : Nat.Prime 1279 := by norm_num
private theorem prime1289 : Nat.Prime 1289 := by norm_num
private theorem prime1297 : Nat.Prime 1297 := by norm_num
private theorem prime1307 : Nat.Prime 1307 := by norm_num
private theorem prime1361 : Nat.Prime 1361 := by norm_num
private theorem prime1373 : Nat.Prime 1373 := by norm_num
private theorem prime1381 : Nat.Prime 1381 := by norm_num
private theorem prime1429 : Nat.Prime 1429 := by norm_num
private theorem prime1451 : Nat.Prime 1451 := by norm_num
private theorem prime1459 : Nat.Prime 1459 := by norm_num
private theorem prime1471 : Nat.Prime 1471 := by norm_num
private theorem prime1511 : Nat.Prime 1511 := by norm_num
private theorem prime1559 : Nat.Prime 1559 := by norm_num
private theorem prime1583 : Nat.Prime 1583 := by norm_num
private theorem prime1607 : Nat.Prime 1607 := by norm_num
private theorem prime1637 : Nat.Prime 1637 := by norm_num
private theorem prime1663 : Nat.Prime 1663 := by norm_num
private theorem prime1789 : Nat.Prime 1789 := by norm_num
private theorem prime1847 : Nat.Prime 1847 := by norm_num
private theorem prime1871 : Nat.Prime 1871 := by norm_num
private theorem prime1879 : Nat.Prime 1879 := by norm_num
private theorem prime1907 : Nat.Prime 1907 := by norm_num
private theorem prime1987 : Nat.Prime 1987 := by norm_num
private theorem prime2017 : Nat.Prime 2017 := by norm_num
private theorem prime2029 : Nat.Prime 2029 := by norm_num
private theorem prime2083 : Nat.Prime 2083 := by norm_num
private theorem prime2099 : Nat.Prime 2099 := by norm_num
private theorem prime2111 : Nat.Prime 2111 := by norm_num
private theorem prime2129 : Nat.Prime 2129 := by norm_num
private theorem prime2131 : Nat.Prime 2131 := by norm_num
private theorem prime2137 : Nat.Prime 2137 := by norm_num
private theorem prime2153 : Nat.Prime 2153 := by norm_num
private theorem prime2251 : Nat.Prime 2251 := by norm_num
private theorem prime2309 : Nat.Prime 2309 := by norm_num
private theorem prime2347 : Nat.Prime 2347 := by norm_num
private theorem prime2447 : Nat.Prime 2447 := by norm_num
private theorem prime2609 : Nat.Prime 2609 := by norm_num
private theorem prime2851 : Nat.Prime 2851 := by norm_num
private theorem prime2903 : Nat.Prime 2903 := by norm_num
private theorem prime2957 : Nat.Prime 2957 := by norm_num
private theorem prime3209 : Nat.Prime 3209 := by norm_num
private theorem prime3491 : Nat.Prime 3491 := by norm_num
private theorem prime3541 : Nat.Prime 3541 := by norm_num
private theorem prime3557 : Nat.Prime 3557 := by norm_num
private theorem prime3637 : Nat.Prime 3637 := by norm_num
private theorem prime3727 : Nat.Prime 3727 := by norm_num
private theorem prime4261 : Nat.Prime 4261 := by norm_num
private theorem prime4327 : Nat.Prime 4327 := by norm_num
private theorem prime4591 : Nat.Prime 4591 := by norm_num
private theorem prime4871 : Nat.Prime 4871 := by norm_num
private theorem prime5077 : Nat.Prime 5077 := by norm_num
private theorem prime5101 : Nat.Prime 5101 := by norm_num
private theorem prime5711 : Nat.Prime 5711 := by norm_num
private theorem prime5821 : Nat.Prime 5821 := by norm_num
private theorem prime6203 : Nat.Prime 6203 := by norm_num
private theorem prime6337 : Nat.Prime 6337 := by norm_num
private theorem prime6343 : Nat.Prime 6343 := by norm_num
private theorem prime6983 : Nat.Prime 6983 := by norm_num
private theorem prime7019 : Nat.Prime 7019 := by norm_num
private theorem prime7499 : Nat.Prime 7499 := by norm_num
private theorem prime7517 : Nat.Prime 7517 := by norm_num
private theorem prime8263 : Nat.Prime 8263 := by norm_num
private theorem prime8389 : Nat.Prime 8389 := by norm_num
private theorem prime8779 : Nat.Prime 8779 := by norm_num
private theorem prime9239 : Nat.Prime 9239 := by norm_num
private theorem prime9419 : Nat.Prime 9419 := by norm_num
private theorem prime9439 : Nat.Prime 9439 := by norm_num
private theorem prime10889 : Nat.Prime 10889 := by norm_num
private theorem prime11131 : Nat.Prime 11131 := by norm_num
private theorem prime11923 : Nat.Prime 11923 := by norm_num
private theorem prime12101 : Nat.Prime 12101 := by norm_num
private theorem prime12583 : Nat.Prime 12583 := by norm_num
private theorem prime12739 : Nat.Prime 12739 := by norm_num
private theorem prime12791 : Nat.Prime 12791 := by norm_num
private theorem prime13451 : Nat.Prime 13451 := by norm_num
private theorem prime13477 : Nat.Prime 13477 := by norm_num
private theorem prime13967 : Nat.Prime 13967 := by norm_num
private theorem prime14051 : Nat.Prime 14051 := by norm_num
private theorem prime15061 : Nat.Prime 15061 := by norm_num
private theorem prime15227 : Nat.Prime 15227 := by norm_num
private theorem prime15787 : Nat.Prime 15787 := by norm_num
private theorem prime16189 : Nat.Prime 16189 := by norm_num
private theorem prime16301 : Nat.Prime 16301 := by norm_num
private theorem prime16889 : Nat.Prime 16889 := by norm_num
private theorem prime17159 : Nat.Prime 17159 := by norm_num
private theorem prime18397 : Nat.Prime 18397 := by norm_num
private theorem prime18749 : Nat.Prime 18749 := by norm_num
private theorem prime20089 : Nat.Prime 20089 := by norm_num
private theorem prime20201 : Nat.Prime 20201 := by norm_num
private theorem prime20771 : Nat.Prime 20771 := by norm_num
private theorem prime22129 : Nat.Prime 22129 := by norm_num
private theorem prime23053 : Nat.Prime 23053 := by norm_num
private theorem prime23593 : Nat.Prime 23593 := by norm_num
private theorem prime24551 : Nat.Prime 24551 := by norm_num
private theorem prime27541 : Nat.Prime 27541 := by norm_num
private theorem prime27697 : Nat.Prime 27697 := by norm_num
private theorem prime28927 : Nat.Prime 28927 := by norm_num
private theorem prime29383 : Nat.Prime 29383 := by norm_num
private theorem prime30931 : Nat.Prime 30931 := by norm_num
private theorem prime31193 : Nat.Prime 31193 := by norm_num
private theorem prime32693 : Nat.Prime 32693 := by norm_num
private theorem prime33749 : Nat.Prime 33749 := by norm_num
private theorem prime38183 : Nat.Prime 38183 := by norm_num
private theorem prime41413 : Nat.Prime 41413 := by norm_num
private theorem prime42433 : Nat.Prime 42433 := by norm_num
private theorem prime43271 : Nat.Prime 43271 := by norm_num
private theorem prime43451 : Nat.Prime 43451 := by norm_num
private theorem prime45307 : Nat.Prime 45307 := by norm_num
private theorem prime47917 : Nat.Prime 47917 := by norm_num
private theorem prime49523 : Nat.Prime 49523 := by norm_num
private theorem prime50333 : Nat.Prime 50333 := by norm_num
private theorem prime58061 : Nat.Prime 58061 := by norm_num
private theorem prime60953 : Nat.Prime 60953 := by norm_num
private theorem prime63149 : Nat.Prime 63149 := by norm_num
private theorem prime73589 : Nat.Prime 73589 := by norm_num
private theorem prime79601 : Nat.Prime 79601 := by norm_num
private theorem prime79627 : Nat.Prime 79627 := by norm_num
private theorem prime81409 : Nat.Prime 81409 := by norm_num
private theorem prime85531 : Nat.Prime 85531 := by norm_num
private theorem prime88301 : Nat.Prime 88301 := by norm_num
private theorem prime104561 : Nat.Prime 104561 := by norm_num
private theorem prime119233 : Nat.Prime 119233 := by norm_num
private theorem prime120623 : Nat.Prime 120623 := by norm_num
private theorem prime125717 : Nat.Prime 125717 := by norm_num
private theorem prime126323 : Nat.Prime 126323 := by norm_num
private theorem prime147089 : Nat.Prime 147089 := by norm_num
private theorem prime147179 : Nat.Prime 147179 := by norm_num
private theorem prime152629 : Nat.Prime 152629 := by norm_num
private theorem prime165653 : Nat.Prime 165653 := by norm_num
private theorem prime176549 : Nat.Prime 176549 := by norm_num
private theorem prime179917 : Nat.Prime 179917 := by norm_num
private theorem prime181787 : Nat.Prime 181787 := by norm_num
private theorem prime190129 : Nat.Prime 190129 := by norm_num
private theorem prime190769 : Nat.Prime 190769 := by norm_num
private theorem prime195581 : Nat.Prime 195581 := by norm_num
private theorem prime198599 : Nat.Prime 198599 := by norm_num
private theorem prime202493 : Nat.Prime 202493 := by norm_num
private theorem prime205703 : Nat.Prime 205703 := by norm_num
private theorem prime209123 : Nat.Prime 209123 := by norm_num
private theorem prime239597 : Nat.Prime 239597 := by norm_num
private theorem prime317609 : Nat.Prime 317609 := by norm_num
private theorem prime337411 : Nat.Prime 337411 := by norm_num
private theorem prime381707 : Nat.Prime 381707 := by norm_num
private theorem prime382429 : Nat.Prime 382429 := by norm_num
private theorem prime404983 : Nat.Prime 404983 := by norm_num
private theorem prime416873 : Nat.Prime 416873 := by norm_num
private theorem prime458219 : Nat.Prime 458219 := by norm_num
private theorem prime502261 : Nat.Prime 502261 := by norm_num
private theorem prime569011 : Nat.Prime 569011 := by norm_num
private theorem prime670489 : Nat.Prime 670489 := by norm_num
private theorem prime693691 : Nat.Prime 693691 := by norm_num
private theorem prime723739 : Nat.Prime 723739 := by norm_num
private theorem prime1034791 : Nat.Prime 1034791 := by norm_num
private theorem prime1101641 : Nat.Prime 1101641 := by norm_num
private theorem prime1112519 : Nat.Prime 1112519 := by norm_num
private theorem prime1262461 : Nat.Prime 1262461 := by norm_num
private theorem prime1372493 : Nat.Prime 1372493 := by norm_num
private theorem prime1782829 : Nat.Prime 1782829 := by norm_num
private theorem prime1828591 : Nat.Prime 1828591 := by norm_num
private theorem prime2100913 : Nat.Prime 2100913 := by norm_num
private theorem prime2225039 : Nat.Prime 2225039 := by norm_num
private theorem prime2693351 : Nat.Prime 2693351 := by norm_num
private theorem prime2879843 : Nat.Prime 2879843 := by norm_num
private theorem prime3710281 : Nat.Prime 3710281 := by norm_num
private theorem prime4760101 : Nat.Prime 4760101 := by norm_num
private theorem prime5040317 : Nat.Prime 5040317 := by norm_num
private theorem prime5489269 : Nat.Prime 5489269 := by norm_num
private theorem prime5649569 : Nat.Prime 5649569 := by norm_num
private theorem prime5759687 : Nat.Prime 5759687 := by norm_num
private theorem prime6591887 : Nat.Prime 6591887 := by norm_num
private theorem prime7260601 : Nat.Prime 7260601 := by norm_num
private theorem prime8639531 : Nat.Prime 8639531 := by norm_num
set_option maxRecDepth 16384 in
private theorem prime12241991 : Nat.Prime 12241991 :=
  pratt 12241991 11 [(⟨_,prime2⟩,1), (⟨_,prime5⟩,1), (⟨_,prime193⟩,1), (⟨_,prime6343⟩,1)] (by decide) (by decide)
set_option maxRecDepth 16384 in
private theorem prime13363687 : Nat.Prime 13363687 :=
  pratt 13363687 6 [(⟨_,prime2⟩,1), (⟨_,prime3⟩,2), (⟨_,prime7⟩,1), (⟨_,prime67⟩,1), (⟨_,prime1583⟩,1)] (by decide) (by decide)
set_option maxRecDepth 16384 in
private theorem prime13478561 : Nat.Prime 13478561 :=
  pratt 13478561 3 [(⟨_,prime2⟩,5), (⟨_,prime5⟩,1), (⟨_,prime61⟩,1), (⟨_,prime1381⟩,1)] (by decide) (by decide)
set_option maxRecDepth 16384 in
private theorem prime14139623 : Nat.Prime 14139623 :=
  pratt 14139623 11 [(⟨_,prime2⟩,1), (⟨_,prime7⟩,1), (⟨_,prime107⟩,1), (⟨_,prime9439⟩,1)] (by decide) (by decide)
set_option maxRecDepth 16384 in
private theorem prime14810623 : Nat.Prime 14810623 :=
  pratt 14810623 6 [(⟨_,prime2⟩,1), (⟨_,prime3⟩,1), (⟨_,prime31⟩,1), (⟨_,prime79627⟩,1)] (by decide) (by decide)
set_option maxRecDepth 16384 in
private theorem prime16195327 : Nat.Prime 16195327 :=
  pratt 16195327 5 [(⟨_,prime2⟩,1), (⟨_,prime3⟩,1), (⟨_,prime7⟩,1), (⟨_,prime167⟩,1), (⟨_,prime2309⟩,1)] (by decide) (by decide)
set_option maxRecDepth 16384 in
private theorem prime17661481 : Nat.Prime 17661481 :=
  pratt 17661481 7 [(⟨_,prime2⟩,3), (⟨_,prime3⟩,1), (⟨_,prime5⟩,1), (⟨_,prime147179⟩,1)] (by decide) (by decide)
set_option maxRecDepth 16384 in
private theorem prime19214903 : Nat.Prime 19214903 :=
  pratt 19214903 5 [(⟨_,prime2⟩,1), (⟨_,prime7⟩,1), (⟨_,prime1372493⟩,1)] (by decide) (by decide)
set_option maxRecDepth 16384 in
private theorem prime20104141 : Nat.Prime 20104141 :=
  pratt 20104141 2 [(⟨_,prime2⟩,2), (⟨_,prime3⟩,1), (⟨_,prime5⟩,1), (⟨_,prime7⟩,1), (⟨_,prime151⟩,1), (⟨_,prime317⟩,1)] (by decide) (by decide)
set_option maxRecDepth 16384 in
private theorem prime26700469 : Nat.Prime 26700469 :=
  pratt 26700469 6 [(⟨_,prime2⟩,2), (⟨_,prime3⟩,1), (⟨_,prime2225039⟩,1)] (by decide) (by decide)
set_option maxRecDepth 16384 in
private theorem prime35765567 : Nat.Prime 35765567 :=
  pratt 35765567 5 [(⟨_,prime2⟩,1), (⟨_,prime53⟩,1), (⟨_,prime337411⟩,1)] (by decide) (by decide)
set_option maxRecDepth 16384 in
private theorem prime41423519 : Nat.Prime 41423519 :=
  pratt 41423519 7 [(⟨_,prime2⟩,1), (⟨_,prime1031⟩,1), (⟨_,prime20089⟩,1)] (by decide) (by decide)
set_option maxRecDepth 16384 in
private theorem prime80226449 : Nat.Prime 80226449 :=
  pratt 80226449 3 [(⟨_,prime2⟩,4), (⟨_,prime359⟩,1), (⟨_,prime13967⟩,1)] (by decide) (by decide)
set_option maxRecDepth 16384 in
private theorem prime82075663 : Nat.Prime 82075663 :=
  pratt 82075663 3 [(⟨_,prime2⟩,1), (⟨_,prime3⟩,2), (⟨_,prime31⟩,1), (⟨_,prime147089⟩,1)] (by decide) (by decide)
set_option maxRecDepth 16384 in
private theorem prime112367383 : Nat.Prime 112367383 :=
  pratt 112367383 3 [(⟨_,prime2⟩,1), (⟨_,prime3⟩,1), (⟨_,prime17⟩,1), (⟨_,prime1101641⟩,1)] (by decide) (by decide)
set_option maxRecDepth 16384 in
private theorem prime134493587 : Nat.Prime 134493587 :=
  pratt 134493587 2 [(⟨_,prime2⟩,1), (⟨_,prime151⟩,1), (⟨_,prime593⟩,1), (⟨_,prime751⟩,1)] (by decide) (by decide)
set_option maxRecDepth 16384 in
private theorem prime137409091 : Nat.Prime 137409091 :=
  pratt 137409091 2 [(⟨_,prime2⟩,1), (⟨_,prime3⟩,1), (⟨_,prime5⟩,1), (⟨_,prime7⟩,1), (⟨_,prime13⟩,1), (⟨_,prime50333⟩,1)] (by decide) (by decide)
set_option maxRecDepth 16384 in
private theorem prime164680097 : Nat.Prime 164680097 :=
  pratt 164680097 3 [(⟨_,prime2⟩,5), (⟨_,prime7⟩,1), (⟨_,prime29⟩,1), (⟨_,prime101⟩,1), (⟨_,prime251⟩,1)] (by decide) (by decide)
set_option maxRecDepth 16384 in
private theorem prime173439989 : Nat.Prime 173439989 :=
  pratt 173439989 2 [(⟨_,prime2⟩,2), (⟨_,prime241⟩,1), (⟨_,prime179917⟩,1)] (by decide) (by decide)
set_option maxRecDepth 16384 in
private theorem prime225401947 : Nat.Prime 225401947 :=
  pratt 225401947 2 [(⟨_,prime2⟩,1), (⟨_,prime3⟩,1), (⟨_,prime7⟩,1), (⟨_,prime11⟩,2), (⟨_,prime17⟩,1), (⟨_,prime2609⟩,1)] (by decide) (by decide)
set_option maxRecDepth 16384 in
private theorem prime320728489 : Nat.Prime 320728489 :=
  pratt 320728489 17 [(⟨_,prime2⟩,3), (⟨_,prime3⟩,1), (⟨_,prime13363687⟩,1)] (by decide) (by decide)
set_option maxRecDepth 16384 in
private theorem prime345244051 : Nat.Prime 345244051 :=
  pratt 345244051 2 [(⟨_,prime2⟩,1), (⟨_,prime3⟩,2), (⟨_,prime5⟩,2), (⟨_,prime587⟩,1), (⟨_,prime1307⟩,1)] (by decide) (by decide)
set_option maxRecDepth 16384 in
private theorem prime352020883 : Nat.Prime 352020883 :=
  pratt 352020883 7 [(⟨_,prime2⟩,1), (⟨_,prime3⟩,1), (⟨_,prime47⟩,1), (⟨_,prime389⟩,1), (⟨_,prime3209⟩,1)] (by decide) (by decide)
set_option maxRecDepth 16384 in
private theorem prime373239067 : Nat.Prime 373239067 :=
  pratt 373239067 5 [(⟨_,prime2⟩,1), (⟨_,prime3⟩,1), (⟨_,prime1373⟩,1), (⟨_,prime45307⟩,1)] (by decide) (by decide)
set_option maxRecDepth 16384 in
private theorem prime403462259 : Nat.Prime 403462259 :=
  pratt 403462259 2 [(⟨_,prime2⟩,1), (⟨_,prime17⟩,1), (⟨_,prime733⟩,1), (⟨_,prime16189⟩,1)] (by decide) (by decide)
set_option maxRecDepth 16384 in
private theorem prime438829873 : Nat.Prime 438829873 :=
  pratt 438829873 7 [(⟨_,prime2⟩,4), (⟨_,prime3⟩,1), (⟨_,prime13⟩,1), (⟨_,prime757⟩,1), (⟨_,prime929⟩,1)] (by decide) (by decide)
set_option maxRecDepth 16384 in
private theorem prime548998297 : Nat.Prime 548998297 :=
  pratt 548998297 15 [(⟨_,prime2⟩,3), (⟨_,prime3⟩,1), (⟨_,prime7⟩,1), (⟨_,prime11⟩,2), (⟨_,prime113⟩,1), (⟨_,prime239⟩,1)] (by decide) (by decide)
set_option maxRecDepth 16384 in
private theorem prime731292017 : Nat.Prime 731292017 :=
  pratt 731292017 5 [(⟨_,prime2⟩,4), (⟨_,prime7⟩,1), (⟨_,prime13⟩,1), (⟨_,prime502261⟩,1)] (by decide) (by decide)
set_option maxRecDepth 16384 in
private theorem prime735479977 : Nat.Prime 735479977 :=
  pratt 735479977 10 [(⟨_,prime2⟩,3), (⟨_,prime3⟩,1), (⟨_,prime7⟩,1), (⟨_,prime11⟩,1), (⟨_,prime17⟩,1), (⟨_,prime41⟩,1), (⟨_,prime571⟩,1)] (by decide) (by decide)
set_option maxRecDepth 16384 in
private theorem prime784431553 : Nat.Prime 784431553 :=
  pratt 784431553 7 [(⟨_,prime2⟩,6), (⟨_,prime3⟩,1), (⟨_,prime107⟩,1), (⟨_,prime38183⟩,1)] (by decide) (by decide)
set_option maxRecDepth 16384 in
private theorem prime857892697 : Nat.Prime 857892697 :=
  pratt 857892697 5 [(⟨_,prime2⟩,3), (⟨_,prime3⟩,1), (⟨_,prime4261⟩,1), (⟨_,prime8389⟩,1)] (by decide) (by decide)
set_option maxRecDepth 16384 in
private theorem prime996246763 : Nat.Prime 996246763 :=
  pratt 996246763 3 [(⟨_,prime2⟩,1), (⟨_,prime3⟩,1), (⟨_,prime7⟩,1), (⟨_,prime2131⟩,1), (⟨_,prime11131⟩,1)] (by decide) (by decide)
set_option maxRecDepth 16384 in
private theorem prime1030579343 : Nat.Prime 1030579343 :=
  pratt 1030579343 15 [(⟨_,prime2⟩,1), (⟨_,prime13⟩,1), (⟨_,prime19⟩,1), (⟨_,prime71⟩,1), (⟨_,prime29383⟩,1)] (by decide) (by decide)
set_option maxRecDepth 16384 in
private theorem prime1045314481 : Nat.Prime 1045314481 :=
  pratt 1045314481 11 [(⟨_,prime2⟩,4), (⟨_,prime3⟩,1), (⟨_,prime5⟩,1), (⟨_,prime7⟩,1), (⟨_,prime503⟩,1), (⟨_,prime1237⟩,1)] (by decide) (by decide)
set_option maxRecDepth 16384 in
private theorem prime1118675627 : Nat.Prime 1118675627 :=
  pratt 1118675627 2 [(⟨_,prime2⟩,1), (⟨_,prime983⟩,1), (⟨_,prime569011⟩,1)] (by decide) (by decide)
set_option maxRecDepth 16384 in
private theorem prime1282154221 : Nat.Prime 1282154221 :=
  pratt 1282154221 2 [(⟨_,prime2⟩,2), (⟨_,prime3⟩,2), (⟨_,prime5⟩,1), (⟨_,prime43⟩,1), (⟨_,prime165653⟩,1)] (by decide) (by decide)
set_option maxRecDepth 16384 in
private theorem prime1951507219 : Nat.Prime 1951507219 :=
  pratt 1951507219 3 [(⟨_,prime2⟩,1), (⟨_,prime3⟩,1), (⟨_,prime1663⟩,1), (⟨_,prime195581⟩,1)] (by decide) (by decide)
set_option maxRecDepth 16384 in
private theorem prime2081279869 : Nat.Prime 2081279869 :=
  pratt 2081279869 6 [(⟨_,prime2⟩,2), (⟨_,prime3⟩,1), (⟨_,prime173439989⟩,1)] (by decide) (by decide)
set_option maxRecDepth 16384 in
private theorem prime2288067121 : Nat.Prime 2288067121 :=
  pratt 2288067121 11 [(⟨_,prime2⟩,4), (⟨_,prime3⟩,2), (⟨_,prime5⟩,1), (⟨_,prime211⟩,1), (⟨_,prime15061⟩,1)] (by decide) (by decide)
set_option maxRecDepth 16384 in
private theorem prime2410055539 : Nat.Prime 2410055539 :=
  pratt 2410055539 2 [(⟨_,prime2⟩,1), (⟨_,prime3⟩,1), (⟨_,prime11⟩,1), (⟨_,prime53⟩,1), (⟨_,prime233⟩,1), (⟨_,prime2957⟩,1)] (by decide) (by decide)
set_option maxRecDepth 16384 in
private theorem prime2948959603 : Nat.Prime 2948959603 :=
  pratt 2948959603 2 [(⟨_,prime2⟩,1), (⟨_,prime3⟩,3), (⟨_,prime131⟩,1), (⟨_,prime416873⟩,1)] (by decide) (by decide)
set_option maxRecDepth 16384 in
private theorem prime3122058431 : Nat.Prime 3122058431 :=
  pratt 3122058431 7 [(⟨_,prime2⟩,1), (⟨_,prime5⟩,1), (⟨_,prime43⟩,1), (⟨_,prime7260601⟩,1)] (by decide) (by decide)
set_option maxRecDepth 16384 in
private theorem prime3732390671 : Nat.Prime 3732390671 :=
  pratt 3732390671 7 [(⟨_,prime2⟩,1), (⟨_,prime5⟩,1), (⟨_,prime373239067⟩,1)] (by decide) (by decide)
set_option maxRecDepth 16384 in
private theorem prime3791519489 : Nat.Prime 3791519489 :=
  pratt 3791519489 3 [(⟨_,prime2⟩,8), (⟨_,prime14810623⟩,1)] (by decide) (by decide)
set_option maxRecDepth 16384 in
private theorem prime4077291899 : Nat.Prime 4077291899 :=
  pratt 4077291899 2 [(⟨_,prime2⟩,1), (⟨_,prime191⟩,1), (⟨_,prime463⟩,1), (⟨_,prime23053⟩,1)] (by decide) (by decide)
set_option maxRecDepth 16384 in
private theorem prime4370291977 : Nat.Prime 4370291977 :=
  pratt 4370291977 5 [(⟨_,prime2⟩,3), (⟨_,prime3⟩,1), (⟨_,prime2129⟩,1), (⟨_,prime85531⟩,1)] (by decide) (by decide)
set_option maxRecDepth 16384 in
private theorem prime4691069813 : Nat.Prime 4691069813 :=
  pratt 4691069813 2 [(⟨_,prime2⟩,2), (⟨_,prime11⟩,2), (⟨_,prime13⟩,1), (⟨_,prime29⟩,1), (⟨_,prime47⟩,1), (⟨_,prime547⟩,1)] (by decide) (by decide)
set_option maxRecDepth 16384 in
private theorem prime5125528129 : Nat.Prime 5125528129 :=
  pratt 5125528129 11 [(⟨_,prime2⟩,6), (⟨_,prime3⟩,1), (⟨_,prime7⟩,1), (⟨_,prime113⟩,1), (⟨_,prime33749⟩,1)] (by decide) (by decide)
set_option maxRecDepth 16384 in
private theorem prime5126490049 : Nat.Prime 5126490049 :=
  pratt 5126490049 11 [(⟨_,prime2⟩,6), (⟨_,prime3⟩,1), (⟨_,prime26700469⟩,1)] (by decide) (by decide)
set_option maxRecDepth 16384 in
private theorem prime8255340151 : Nat.Prime 8255340151 :=
  pratt 8255340151 3 [(⟨_,prime2⟩,1), (⟨_,prime3⟩,1), (⟨_,prime5⟩,2), (⟨_,prime1297⟩,1), (⟨_,prime42433⟩,1)] (by decide) (by decide)
set_option maxRecDepth 16384 in
private theorem prime9046531379 : Nat.Prime 9046531379 :=
  pratt 9046531379 2 [(⟨_,prime2⟩,1), (⟨_,prime2153⟩,1), (⟨_,prime2100913⟩,1)] (by decide) (by decide)
set_option maxRecDepth 16384 in
private theorem prime9196724293 : Nat.Prime 9196724293 :=
  pratt 9196724293 5 [(⟨_,prime2⟩,2), (⟨_,prime3⟩,1), (⟨_,prime7⟩,1), (⟨_,prime37⟩,1), (⟨_,prime61⟩,1), (⟨_,prime179⟩,1), (⟨_,prime271⟩,1)] (by decide) (by decide)
set_option maxRecDepth 16384 in
private theorem prime9424876429 : Nat.Prime 9424876429 :=
  pratt 9424876429 2 [(⟨_,prime2⟩,2), (⟨_,prime3⟩,2), (⟨_,prime11⟩,1), (⟨_,prime23⟩,1), (⟨_,prime1034791⟩,1)] (by decide) (by decide)
set_option maxRecDepth 16384 in
private theorem prime10017758701 : Nat.Prime 10017758701 :=
  pratt 10017758701 7 [(⟨_,prime2⟩,2), (⟨_,prime3⟩,3), (⟨_,prime5⟩,2), (⟨_,prime3710281⟩,1)] (by decide) (by decide)
set_option maxRecDepth 16384 in
private theorem prime11602432097 : Nat.Prime 11602432097 :=
  pratt 11602432097 3 [(⟨_,prime2⟩,5), (⟨_,prime1907⟩,1), (⟨_,prime190129⟩,1)] (by decide) (by decide)
set_option maxRecDepth 16384 in
private theorem prime17429036957 : Nat.Prime 17429036957 :=
  pratt 17429036957 2 [(⟨_,prime2⟩,2), (⟨_,prime17⟩,1), (⟨_,prime2029⟩,1), (⟨_,prime126323⟩,1)] (by decide) (by decide)
set_option maxRecDepth 16384 in
private theorem prime18826357273 : Nat.Prime 18826357273 :=
  pratt 18826357273 7 [(⟨_,prime2⟩,3), (⟨_,prime3⟩,1), (⟨_,prime784431553⟩,1)] (by decide) (by decide)
set_option maxRecDepth 16384 in
private theorem prime20502112517 : Nat.Prime 20502112517 :=
  pratt 20502112517 2 [(⟨_,prime2⟩,2), (⟨_,prime5125528129⟩,1)] (by decide) (by decide)
set_option maxRecDepth 16384 in
private theorem prime53081272847 : Nat.Prime 53081272847 :=
  pratt 53081272847 5 [(⟨_,prime2⟩,1), (⟨_,prime7⟩,1), (⟨_,prime3791519489⟩,1)] (by decide) (by decide)
set_option maxRecDepth 16384 in
private theorem prime69385199981 : Nat.Prime 69385199981 :=
  pratt 69385199981 2 [(⟨_,prime2⟩,2), (⟨_,prime5⟩,1), (⟨_,prime97⟩,1), (⟨_,prime35765567⟩,1)] (by decide) (by decide)
set_option maxRecDepth 16384 in
private theorem prime79774904689 : Nat.Prime 79774904689 :=
  pratt 79774904689 17 [(⟨_,prime2⟩,4), (⟨_,prime3⟩,1), (⟨_,prime10889⟩,1), (⟨_,prime152629⟩,1)] (by decide) (by decide)
set_option maxRecDepth 16384 in
private theorem prime82006425113 : Nat.Prime 82006425113 :=
  pratt 82006425113 3 [(⟨_,prime2⟩,3), (⟨_,prime23⟩,1), (⟨_,prime31⟩,1), (⟨_,prime71⟩,1), (⟨_,prime202493⟩,1)] (by decide) (by decide)
set_option maxRecDepth 16384 in
private theorem prime83376372491 : Nat.Prime 83376372491 :=
  pratt 83376372491 6 [(⟨_,prime2⟩,1), (⟨_,prime5⟩,1), (⟨_,prime67⟩,1), (⟨_,prime127⟩,1), (⟨_,prime193⟩,1), (⟨_,prime5077⟩,1)] (by decide) (by decide)
set_option maxRecDepth 16384 in
private theorem prime101478375389 : Nat.Prime 101478375389 :=
  pratt 101478375389 2 [(⟨_,prime2⟩,2), (⟨_,prime13⟩,1), (⟨_,prime1951507219⟩,1)] (by decide) (by decide)
set_option maxRecDepth 16384 in
private theorem prime115395497647 : Nat.Prime 115395497647 :=
  pratt 115395497647 3 [(⟨_,prime2⟩,1), (⟨_,prime3⟩,1), (⟨_,prime11⟩,1), (⟨_,prime13⟩,1), (⟨_,prime134493587⟩,1)] (by decide) (by decide)
set_option maxRecDepth 16384 in
private theorem prime217543253489 : Nat.Prime 217543253489 :=
  pratt 217543253489 3 [(⟨_,prime2⟩,4), (⟨_,prime11⟩,2), (⟨_,prime112367383⟩,1)] (by decide) (by decide)
set_option maxRecDepth 16384 in
private theorem prime218676544379 : Nat.Prime 218676544379 :=
  pratt 218676544379 2 [(⟨_,prime2⟩,1), (⟨_,prime271⟩,1), (⟨_,prime403462259⟩,1)] (by decide) (by decide)
set_option maxRecDepth 16384 in
private theorem prime240001819219 : Nat.Prime 240001819219 :=
  pratt 240001819219 2 [(⟨_,prime2⟩,1), (⟨_,prime3⟩,2), (⟨_,prime7⟩,1), (⟨_,prime347⟩,1), (⟨_,prime5489269⟩,1)] (by decide) (by decide)
set_option maxRecDepth 16384 in
private theorem prime328021650613 : Nat.Prime 328021650613 :=
  pratt 328021650613 2 [(⟨_,prime2⟩,2), (⟨_,prime3⟩,2), (⟨_,prime149⟩,1), (⟨_,prime151⟩,1), (⟨_,prime404983⟩,1)] (by decide) (by decide)
set_option maxRecDepth 16384 in
private theorem prime604046595797 : Nat.Prime 604046595797 :=
  pratt 604046595797 2 [(⟨_,prime2⟩,2), (⟨_,prime7⟩,1), (⟨_,prime131⟩,1), (⟨_,prime164680097⟩,1)] (by decide) (by decide)
set_option maxRecDepth 16384 in
private theorem prime753054290921 : Nat.Prime 753054290921 :=
  pratt 753054290921 3 [(⟨_,prime2⟩,3), (⟨_,prime5⟩,1), (⟨_,prime18826357273⟩,1)] (by decide) (by decide)
set_option maxRecDepth 16384 in
private theorem prime816209018377 : Nat.Prime 816209018377 :=
  pratt 816209018377 5 [(⟨_,prime2⟩,3), (⟨_,prime3⟩,1), (⟨_,prime821⟩,1), (⟨_,prime41423519⟩,1)] (by decide) (by decide)
set_option maxRecDepth 16384 in
private theorem prime1312078502837 : Nat.Prime 1312078502837 :=
  pratt 1312078502837 2 [(⟨_,prime2⟩,2), (⟨_,prime58061⟩,1), (⟨_,prime5649569⟩,1)] (by decide) (by decide)
set_option maxRecDepth 16384 in
private theorem prime3882515956373 : Nat.Prime 3882515956373 :=
  pratt 3882515956373 2 [(⟨_,prime2⟩,2), (⟨_,prime47⟩,1), (⟨_,prime157⟩,1), (⟨_,prime2083⟩,1), (⟨_,prime63149⟩,1)] (by decide) (by decide)
set_option maxRecDepth 16384 in
private theorem prime5248258933949 : Nat.Prime 5248258933949 :=
  pratt 5248258933949 2 [(⟨_,prime2⟩,2), (⟨_,prime5821⟩,1), (⟨_,prime225401947⟩,1)] (by decide) (by decide)
set_option maxRecDepth 16384 in
private theorem prime6024434327369 : Nat.Prime 6024434327369 :=
  pratt 6024434327369 3 [(⟨_,prime2⟩,3), (⟨_,prime753054290921⟩,1)] (by decide) (by decide)
set_option maxRecDepth 16384 in
private theorem prime6400920107929 : Nat.Prime 6400920107929 :=
  pratt 6400920107929 37 [(⟨_,prime2⟩,3), (⟨_,prime3⟩,1), (⟨_,prime29⟩,1), (⟨_,prime9196724293⟩,1)] (by decide) (by decide)
set_option maxRecDepth 16384 in
private theorem prime19324707008491 : Nat.Prime 19324707008491 :=
  pratt 19324707008491 14 [(⟨_,prime2⟩,1), (⟨_,prime3⟩,2), (⟨_,prime5⟩,1), (⟨_,prime13⟩,1), (⟨_,prime43271⟩,1), (⟨_,prime381707⟩,1)] (by decide) (by decide)
set_option maxRecDepth 16384 in
private theorem prime20992964459513 : Nat.Prime 20992964459513 :=
  pratt 20992964459513 3 [(⟨_,prime2⟩,3), (⟨_,prime331⟩,1), (⟨_,prime431⟩,1), (⟨_,prime2447⟩,1), (⟨_,prime7517⟩,1)] (by decide) (by decide)
set_option maxRecDepth 16384 in
private theorem prime25763355412997 : Nat.Prime 25763355412997 :=
  pratt 25763355412997 2 [(⟨_,prime2⟩,2), (⟨_,prime1373⟩,1), (⟨_,prime4691069813⟩,1)] (by decide) (by decide)
set_option maxRecDepth 16384 in
private theorem prime33971921180017 : Nat.Prime 33971921180017 :=
  pratt 33971921180017 5 [(⟨_,prime2⟩,4), (⟨_,prime3⟩,1), (⟨_,prime61⟩,1), (⟨_,prime11602432097⟩,1)] (by decide) (by decide)
set_option maxRecDepth 16384 in
private theorem prime78869440083923 : Nat.Prime 78869440083923 :=
  pratt 78869440083923 2 [(⟨_,prime2⟩,1), (⟨_,prime17⟩,1), (⟨_,prime743⟩,1), (⟨_,prime3122058431⟩,1)] (by decide) (by decide)
set_option maxRecDepth 16384 in
private theorem prime83971793041537 : Nat.Prime 83971793041537 :=
  pratt 83971793041537 5 [(⟨_,prime2⟩,7), (⟨_,prime3⟩,1), (⟨_,prime218676544379⟩,1)] (by decide) (by decide)
set_option maxRecDepth 16384 in
private theorem prime106859444289877 : Nat.Prime 106859444289877 :=
  pratt 106859444289877 2 [(⟨_,prime2⟩,2), (⟨_,prime3⟩,2), (⟨_,prime23⟩,1), (⟨_,prime47917⟩,1), (⟨_,prime2693351⟩,1)] (by decide) (by decide)
set_option maxRecDepth 16384 in
private theorem prime142475639046157 : Nat.Prime 142475639046157 :=
  pratt 142475639046157 5 [(⟨_,prime2⟩,2), (⟨_,prime3⟩,3), (⟨_,prime13⟩,1), (⟨_,prime101478375389⟩,1)] (by decide) (by decide)
set_option maxRecDepth 16384 in
private theorem prime252124333745929 : Nat.Prime 252124333745929 :=
  pratt 252124333745929 11 [(⟨_,prime2⟩,3), (⟨_,prime3⟩,1), (⟨_,prime7⟩,1), (⟨_,prime71⟩,1), (⟨_,prime163⟩,1), (⟨_,prime283⟩,1), (⟨_,prime458219⟩,1)] (by decide) (by decide)
set_option maxRecDepth 16384 in
private theorem prime269030719565681 : Nat.Prime 269030719565681 :=
  pratt 269030719565681 3 [(⟨_,prime2⟩,4), (⟨_,prime5⟩,1), (⟨_,prime17⟩,1), (⟨_,prime53⟩,1), (⟨_,prime3732390671⟩,1)] (by decide) (by decide)
set_option maxRecDepth 16384 in
private theorem prime335886783387017 : Nat.Prime 335886783387017 :=
  pratt 335886783387017 3 [(⟨_,prime2⟩,3), (⟨_,prime193⟩,1), (⟨_,prime217543253489⟩,1)] (by decide) (by decide)
set_option maxRecDepth 16384 in
private theorem prime1343546874362113 : Nat.Prime 1343546874362113 :=
  pratt 1343546874362113 5 [(⟨_,prime2⟩,8), (⟨_,prime3⟩,1), (⟨_,prime7⟩,1), (⟨_,prime28927⟩,1), (⟨_,prime8639531⟩,1)] (by decide) (by decide)
set_option maxRecDepth 16384 in
private theorem prime4623812776487869 : Nat.Prime 4623812776487869 :=
  pratt 4623812776487869 2 [(⟨_,prime2⟩,2), (⟨_,prime3⟩,1), (⟨_,prime19⟩,1), (⟨_,prime29⟩,1), (⟨_,prime382429⟩,1), (⟨_,prime1828591⟩,1)] (by decide) (by decide)
set_option maxRecDepth 16384 in
private theorem prime5374186979076613 : Nat.Prime 5374186979076613 :=
  pratt 5374186979076613 2 [(⟨_,prime2⟩,2), (⟨_,prime3⟩,2), (⟨_,prime17⟩,1), (⟨_,prime313⟩,1), (⟨_,prime4871⟩,1), (⟨_,prime5759687⟩,1)] (by decide) (by decide)
set_option maxRecDepth 16384 in
private theorem prime14842599666816583 : Nat.Prime 14842599666816583 :=
  pratt 14842599666816583 3 [(⟨_,prime2⟩,1), (⟨_,prime3⟩,2), (⟨_,prime53⟩,1), (⟨_,prime373⟩,1), (⟨_,prime571⟩,1), (⟨_,prime5711⟩,1), (⟨_,prime12791⟩,1)] (by decide) (by decide)
set_option maxRecDepth 16384 in
private theorem prime15065720295678137 : Nat.Prime 15065720295678137 :=
  pratt 15065720295678137 3 [(⟨_,prime2⟩,3), (⟨_,prime7⟩,1), (⟨_,prime269030719565681⟩,1)] (by decide) (by decide)
set_option maxRecDepth 16384 in
private theorem prime21496747708957721 : Nat.Prime 21496747708957721 :=
  pratt 21496747708957721 3 [(⟨_,prime2⟩,3), (⟨_,prime5⟩,1), (⟨_,prime17⟩,1), (⟨_,prime313⟩,1), (⟨_,prime937⟩,1), (⟨_,prime4871⟩,1), (⟨_,prime22129⟩,1)] (by decide) (by decide)
set_option maxRecDepth 16384 in
private theorem prime22104958944351427 : Nat.Prime 22104958944351427 :=
  pratt 22104958944351427 3 [(⟨_,prime2⟩,1), (⟨_,prime3⟩,1), (⟨_,prime11⟩,1), (⟨_,prime13⟩,1), (⟨_,prime25763355412997⟩,1)] (by decide) (by decide)
set_option maxRecDepth 16384 in
private theorem prime28662329518331633 : Nat.Prime 28662329518331633 :=
  pratt 28662329518331633 3 [(⟨_,prime2⟩,4), (⟨_,prime349⟩,1), (⟨_,prime7019⟩,1), (⟨_,prime731292017⟩,1)] (by decide) (by decide)
set_option maxRecDepth 16384 in
private theorem prime85986990421133437 : Nat.Prime 85986990421133437 :=
  pratt 85986990421133437 2 [(⟨_,prime2⟩,2), (⟨_,prime3⟩,4), (⟨_,prime15227⟩,1), (⟨_,prime17429036957⟩,1)] (by decide) (by decide)
set_option maxRecDepth 16384 in
private theorem prime170042512820937989 : Nat.Prime 170042512820937989 :=
  pratt 170042512820937989 2 [(⟨_,prime2⟩,2), (⟨_,prime7⟩,2), (⟨_,prime11⟩,1), (⟨_,prime78869440083923⟩,1)] (by decide) (by decide)
set_option maxRecDepth 16384 in
private theorem prime343947954219979597 : Nat.Prime 343947954219979597 :=
  pratt 343947954219979597 2 [(⟨_,prime2⟩,2), (⟨_,prime3⟩,1), (⟨_,prime28662329518331633⟩,1)] (by decide) (by decide)
set_option maxRecDepth 16384 in
private theorem prime1375791775410173113 : Nat.Prime 1375791775410173113 :=
  pratt 1375791775410173113 7 [(⟨_,prime2⟩,3), (⟨_,prime3⟩,2), (⟨_,prime283⟩,1), (⟨_,prime1237⟩,1), (⟨_,prime81409⟩,1), (⟨_,prime670489⟩,1)] (by decide) (by decide)
set_option maxRecDepth 16384 in
private theorem prime5503167091687953749 : Nat.Prime 5503167091687953749 :=
  pratt 5503167091687953749 2 [(⟨_,prime2⟩,2), (⟨_,prime9419⟩,1), (⟨_,prime198599⟩,1), (⟨_,prime735479977⟩,1)] (by decide) (by decide)
set_option maxRecDepth 16384 in
private theorem prime22012668280494746321 : Nat.Prime 22012668280494746321 :=
  pratt 22012668280494746321 3 [(⟨_,prime2⟩,4), (⟨_,prime5⟩,1), (⟨_,prime157⟩,1), (⟨_,prime271⟩,1), (⟨_,prime653⟩,1), (⟨_,prime809⟩,1), (⟨_,prime12241991⟩,1)] (by decide) (by decide)
set_option maxRecDepth 16384 in
private theorem prime88050672949464848261 : Nat.Prime 88050672949464848261 :=
  pratt 88050672949464848261 2 [(⟨_,prime2⟩,2), (⟨_,prime5⟩,1), (⟨_,prime11⟩,1), (⟨_,prime31⟩,1), (⟨_,prime2017⟩,1), (⟨_,prime6400920107929⟩,1)] (by decide) (by decide)
set_option maxRecDepth 16384 in
private theorem prime129938386644862094639 : Nat.Prime 129938386644862094639 :=
  pratt 129938386644862094639 7 [(⟨_,prime2⟩,1), (⟨_,prime14051⟩,1), (⟨_,prime4623812776487869⟩,1)] (by decide) (by decide)
set_option maxRecDepth 16384 in
private theorem prime352202691187424754637 : Nat.Prime 352202691187424754637 :=
  pratt 352202691187424754637 2 [(⟨_,prime2⟩,2), (⟨_,prime3⟩,1), (⟨_,prime352020883⟩,1), (⟨_,prime83376372491⟩,1)] (by decide) (by decide)
set_option maxRecDepth 16384 in
private theorem prime403383352605548502391 : Nat.Prime 403383352605548502391 :=
  pratt 403383352605548502391 15 [(⟨_,prime2⟩,1), (⟨_,prime3⟩,1), (⟨_,prime5⟩,1), (⟨_,prime7⟩,1), (⟨_,prime23⟩,1), (⟨_,prime723739⟩,1), (⟨_,prime115395497647⟩,1)] (by decide) (by decide)
set_option maxRecDepth 16384 in
private theorem prime440750193231871267489 : Nat.Prime 440750193231871267489 :=
  pratt 440750193231871267489 7 [(⟨_,prime2⟩,5), (⟨_,prime3⟩,4), (⟨_,prime170042512820937989⟩,1)] (by decide) (by decide)
set_option maxRecDepth 16384 in
private theorem prime1408810763953479925513 : Nat.Prime 1408810763953479925513 :=
  pratt 1408810763953479925513 7 [(⟨_,prime2⟩,3), (⟨_,prime3⟩,2), (⟨_,prime1511⟩,1), (⟨_,prime1871⟩,1), (⟨_,prime2347⟩,1), (⟨_,prime2948959603⟩,1)] (by decide) (by decide)
set_option maxRecDepth 16384 in
private theorem prime5635243054221481516513 : Nat.Prime 5635243054221481516513 :=
  pratt 5635243054221481516513 7 [(⟨_,prime2⟩,5), (⟨_,prime3⟩,1), (⟨_,prime47⟩,1), (⟨_,prime1847⟩,1), (⟨_,prime12739⟩,1), (⟨_,prime53081272847⟩,1)] (by decide) (by decide)
set_option maxRecDepth 16384 in
private theorem prime22540972213701049695313 : Nat.Prime 22540972213701049695313 :=
  pratt 22540972213701049695313 7 [(⟨_,prime2⟩,4), (⟨_,prime3⟩,1), (⟨_,prime11⟩,1), (⟨_,prime23⟩,1), (⟨_,prime31⟩,1), (⟨_,prime89⟩,1), (⟨_,prime197⟩,1), (⟨_,prime3557⟩,1), (⟨_,prime4591⟩,1), (⟨_,prime209123⟩,1)] (by decide) (by decide)
set_option maxRecDepth 16384 in
private theorem prime28057502550947016769493 : Nat.Prime 28057502550947016769493 :=
  pratt 28057502550947016769493 2 [(⟨_,prime2⟩,2), (⟨_,prime13⟩,1), (⟨_,prime190769⟩,1), (⟨_,prime693691⟩,1), (⟨_,prime4077291899⟩,1)] (by decide) (by decide)
set_option maxRecDepth 16384 in
private theorem prime28223251122624931574293 : Nat.Prime 28223251122624931574293 :=
  pratt 28223251122624931574293 18 [(⟨_,prime2⟩,2), (⟨_,prime3⟩,1), (⟨_,prime7⟩,1), (⟨_,prime13⟩,1), (⟨_,prime23⟩,1), (⟨_,prime16195327⟩,1), (⟨_,prime69385199981⟩,1)] (by decide) (by decide)
set_option maxRecDepth 16384 in
private theorem prime30054629615932490255339 : Nat.Prime 30054629615932490255339 :=
  pratt 30054629615932490255339 2 [(⟨_,prime2⟩,1), (⟨_,prime18749⟩,1), (⟨_,prime23593⟩,1), (⟨_,prime33971921180017⟩,1)] (by decide) (by decide)
set_option maxRecDepth 16384 in
private theorem prime90163888850133046771073 : Nat.Prime 90163888850133046771073 :=
  pratt 90163888850133046771073 3 [(⟨_,prime2⟩,7), (⟨_,prime6591887⟩,1), (⟨_,prime106859444289877⟩,1)] (by decide) (by decide)
set_option maxRecDepth 16384 in
private theorem prime360655555391189883064069 : Nat.Prime 360655555391189883064069 :=
  pratt 360655555391189883064069 2 [(⟨_,prime2⟩,2), (⟨_,prime3⟩,1), (⟨_,prime30054629615932490255339⟩,1)] (by decide) (by decide)
set_option maxRecDepth 16384 in
private theorem prime1442622221539280521292281 : Nat.Prime 1442622221539280521292281 :=
  pratt 1442622221539280521292281 31 [(⟨_,prime2⟩,3), (⟨_,prime3⟩,1), (⟨_,prime5⟩,1), (⟨_,prime7⟩,1), (⟨_,prime13⟩,1), (⟨_,prime17⟩,1), (⟨_,prime41⟩,1), (⟨_,prime345244051⟩,1), (⟨_,prime548998297⟩,1)] (by decide) (by decide)
set_option maxRecDepth 16384 in
private theorem prime5770488886146930480783617 : Nat.Prime 5770488886146930480783617 :=
  pratt 5770488886146930480783617 3 [(⟨_,prime2⟩,8), (⟨_,prime113⟩,1), (⟨_,prime13451⟩,1), (⟨_,prime24551⟩,1), (⟨_,prime604046595797⟩,1)] (by decide) (by decide)
set_option maxRecDepth 16384 in
private theorem prime23081955544526572296821461 : Nat.Prime 23081955544526572296821461 :=
  pratt 23081955544526572296821461 2 [(⟨_,prime2⟩,2), (⟨_,prime3⟩,1), (⟨_,prime5⟩,1), (⟨_,prime11⟩,1), (⟨_,prime31⟩,1), (⟨_,prime983⟩,1), (⟨_,prime6337⟩,1), (⟨_,prime181787⟩,1), (⟨_,prime996246763⟩,1)] (by decide) (by decide)
set_option maxRecDepth 16384 in
private theorem prime92327822178065522769743881 : Nat.Prime 92327822178065522769743881 :=
  pratt 92327822178065522769743881 28 [(⟨_,prime2⟩,3), (⟨_,prime3⟩,1), (⟨_,prime5⟩,1), (⟨_,prime11⟩,1), (⟨_,prime13⟩,1), (⟨_,prime31⟩,1), (⟨_,prime397⟩,1), (⟨_,prime438829873⟩,1), (⟨_,prime996246763⟩,1)] (by decide) (by decide)
set_option maxRecDepth 16384 in
private theorem prime95264693295529763998940333 : Nat.Prime 95264693295529763998940333 :=
  pratt 95264693295529763998940333 2 [(⟨_,prime2⟩,2), (⟨_,prime7⟩,1), (⟨_,prime11⟩,1), (⟨_,prime17⟩,1), (⟨_,prime16889⟩,1), (⟨_,prime1030579343⟩,1), (⟨_,prime1045314481⟩,1)] (by decide) (by decide)
set_option maxRecDepth 16384 in
private theorem prime369311288712017492573723833 : Nat.Prime 369311288712017492573723833 :=
  pratt 369311288712017492573723833 5 [(⟨_,prime2⟩,3), (⟨_,prime3⟩,1), (⟨_,prime29⟩,1), (⟨_,prime1429⟩,1), (⟨_,prime19214903⟩,1), (⟨_,prime19324707008491⟩,1)] (by decide) (by decide)
set_option maxRecDepth 16384 in
private theorem prime1477245154847254641944056609 : Nat.Prime 1477245154847254641944056609 :=
  pratt 1477245154847254641944056609 11 [(⟨_,prime2⟩,5), (⟨_,prime3⟩,1), (⟨_,prime107⟩,1), (⟨_,prime199⟩,1), (⟨_,prime32693⟩,1), (⟨_,prime22104958944351427⟩,1)] (by decide) (by decide)
set_option maxRecDepth 16384 in
private theorem prime5908980619385213702138979713 : Nat.Prime 5908980619385213702138979713 :=
  pratt 5908980619385213702138979713 3 [(⟨_,prime2⟩,7), (⟨_,prime31⟩,1), (⟨_,prime829⟩,1), (⟨_,prime119233⟩,1), (⟨_,prime15065720295678137⟩,1)] (by decide) (by decide)
set_option maxRecDepth 16384 in
private theorem prime8546322251764746372210303287 : Nat.Prime 8546322251764746372210303287 :=
  pratt 8546322251764746372210303287 5 [(⟨_,prime2⟩,1), (⟨_,prime1559⟩,1), (⟨_,prime125717⟩,1), (⟨_,prime2410055539⟩,1), (⟨_,prime9046531379⟩,1)] (by decide) (by decide)
set_option maxRecDepth 16384 in
private theorem prime23635922477538463178726792941 : Nat.Prime 23635922477538463178726792941 :=
  pratt 23635922477538463178726792941 6 [(⟨_,prime2⟩,2), (⟨_,prime3⟩,1), (⟨_,prime5⟩,1), (⟨_,prime17⟩,1), (⟨_,prime3727⟩,1), (⟨_,prime88301⟩,1), (⟨_,prime82075663⟩,1), (⟨_,prime857892697⟩,1)] (by decide) (by decide)
set_option maxRecDepth 16384 in
private theorem prime94543689910150808822397375313 : Nat.Prime 94543689910150808822397375313 :=
  pratt 94543689910150808822397375313 5 [(⟨_,prime2⟩,4), (⟨_,prime3⟩,1), (⟨_,prime7⟩,1), (⟨_,prime8779⟩,1), (⟨_,prime8255340151⟩,1), (⟨_,prime3882515956373⟩,1)] (by decide) (by decide)
set_option maxRecDepth 16384 in
private theorem prime378174759640600626238866818629 : Nat.Prime 378174759640600626238866818629 :=
  pratt 378174759640600626238866818629 6 [(⟨_,prime2⟩,2), (⟨_,prime3⟩,1), (⟨_,prime271⟩,1), (⟨_,prime816209018377⟩,1), (⟨_,prime142475639046157⟩,1)] (by decide) (by decide)
set_option maxRecDepth 16384 in
private theorem prime1512699038562379893182537358293 : Nat.Prime 1512699038562379893182537358293 :=
  pratt 1512699038562379893182537358293 2 [(⟨_,prime2⟩,2), (⟨_,prime13478561⟩,1), (⟨_,prime28057502550947016769493⟩,1)] (by decide) (by decide)
set_option maxRecDepth 16384 in
private theorem prime6050796154249460434247101960517 : Nat.Prime 6050796154249460434247101960517 :=
  pratt 6050796154249460434247101960517 5 [(⟨_,prime2⟩,2), (⟨_,prime7⟩,1), (⟨_,prime11⟩,1), (⟨_,prime23⟩,1), (⟨_,prime239597⟩,1), (⟨_,prime14139623⟩,1), (⟨_,prime252124333745929⟩,1)] (by decide) (by decide)
set_option maxRecDepth 16384 in
private theorem prime24203184616997793034708251100057 : Nat.Prime 24203184616997793034708251100057 :=
  pratt 24203184616997793034708251100057 10 [(⟨_,prime2⟩,3), (⟨_,prime3⟩,1), (⟨_,prime2288067121⟩,1), (⟨_,prime440750193231871267489⟩,1)] (by decide) (by decide)
set_option maxRecDepth 16384 in
private theorem prime96812738467991046904398315635137 : Nat.Prime 96812738467991046904398315635137 :=
  pratt 96812738467991046904398315635137 5 [(⟨_,prime2⟩,6), (⟨_,prime3⟩,1), (⟨_,prime59⟩,1), (⟨_,prime8546322251764746372210303287⟩,1)] (by decide) (by decide)
set_option maxRecDepth 16384 in
private theorem prime387250953871963937148723885010517 : Nat.Prime 387250953871963937148723885010517 :=
  pratt 387250953871963937148723885010517 2 [(⟨_,prime2⟩,2), (⟨_,prime240001819219⟩,1), (⟨_,prime403383352605548502391⟩,1)] (by decide) (by decide)
set_option maxRecDepth 16384 in
private theorem prime1549003815487855025018161782733409 : Nat.Prime 1549003815487855025018161782733409 :=
  pratt 1549003815487855025018161782733409 3 [(⟨_,prime2⟩,5), (⟨_,prime71⟩,1), (⟨_,prime1163⟩,1), (⟨_,prime20771⟩,1), (⟨_,prime28223251122624931574293⟩,1)] (by decide) (by decide)
set_option maxRecDepth 16384 in
private theorem prime6196015261951418652919179616316581 : Nat.Prime 6196015261951418652919179616316581 :=
  pratt 6196015261951418652919179616316581 18 [(⟨_,prime2⟩,2), (⟨_,prime3⟩,1), (⟨_,prime5⟩,1), (⟨_,prime13⟩,1), (⟨_,prime1789⟩,1), (⟨_,prime9239⟩,1), (⟨_,prime79774904689⟩,1), (⟨_,prime6024434327369⟩,1)] (by decide) (by decide)
set_option maxRecDepth 16384 in
private theorem prime24784061047805673943759733458520081 : Nat.Prime 24784061047805673943759733458520081 :=
  pratt 24784061047805673943759733458520081 3 [(⟨_,prime2⟩,4), (⟨_,prime5⟩,1), (⟨_,prime67⟩,1), (⟨_,prime89⟩,1), (⟨_,prime2137⟩,1), (⟨_,prime17661481⟩,1), (⟨_,prime137409091⟩,1), (⟨_,prime10017758701⟩,1)] (by decide) (by decide)
set_option maxRecDepth 16384 in
private theorem prime99136244191222686424201143739632529 : Nat.Prime 99136244191222686424201143739632529 :=
  pratt 99136244191222686424201143739632529 29 [(⟨_,prime2⟩,4), (⟨_,prime3⟩,1), (⟨_,prime3637⟩,1), (⟨_,prime4370291977⟩,1), (⟨_,prime129938386644862094639⟩,1)] (by decide) (by decide)
set_option maxRecDepth 16384 in
private theorem prime396544976764890732338464874823605221 : Nat.Prime 396544976764890732338464874823605221 :=
  pratt 396544976764890732338464874823605221 2 [(⟨_,prime2⟩,2), (⟨_,prime3⟩,1), (⟨_,prime5⟩,1), (⟨_,prime7⟩,1), (⟨_,prime89⟩,1), (⟨_,prime103⟩,1), (⟨_,prime6203⟩,1), (⟨_,prime1118675627⟩,1), (⟨_,prime14842599666816583⟩,1)] (by decide) (by decide)
set_option maxRecDepth 16384 in
private theorem prime1586179907059562924010523619240451017 : Nat.Prime 1586179907059562924010523619240451017 :=
  pratt 1586179907059562924010523619240451017 3 [(⟨_,prime2⟩,3), (⟨_,prime2081279869⟩,1), (⟨_,prime95264693295529763998940333⟩,1)] (by decide) (by decide)
set_option maxRecDepth 16384 in
private theorem prime6344719628238251628359839996278185941 : Nat.Prime 6344719628238251628359839996278185941 :=
  pratt 6344719628238251628359839996278185941 2 [(⟨_,prime2⟩,2), (⟨_,prime3⟩,1), (⟨_,prime5⟩,1), (⟨_,prime47⟩,1), (⟨_,prime53⟩,1), (⟨_,prime17159⟩,1), (⟨_,prime30931⟩,1), (⟨_,prime1782829⟩,1), (⟨_,prime4760101⟩,1), (⟨_,prime9424876429⟩,1)] (by decide) (by decide)

private def Covers (a b : ℕ) : Prop := ∀ n : ℕ, a ≤ n → n ≤ b →
  ∃ x y : ℕ, n < x ∧ n < y ∧ Nat.Prime (x^2+y^2) ∧ x^2+y^2 ≤ 2*(2*n+1)^2

private theorem block (a b x y : ℕ) (hx : b < x) (hy : b < y)
    (hp : Nat.Prime (x^2+y^2)) (hb : x^2+y^2 ≤ 2*(2*a+1)^2) : Covers a b := by
  intro n hna hnb
  refine ⟨x,y,lt_of_le_of_lt hnb hx,lt_of_le_of_lt hnb hy,hp,?_⟩
  exact hb.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))

private theorem append {a b c : ℕ} (first : Covers a b) (second : Covers (b+1) c) :
    Covers a c := by
  intro n hn hn'
  by_cases h : n ≤ b
  · exact first n hn h
  · exact second n (by omega) hn'

private theorem block0 : Covers 0 0 :=
  block 0 0 1 1 (by decide) (by decide) prime2 (by decide)
private theorem block1 : Covers 1 1 :=
  block 1 1 2 3 (by decide) (by decide) prime13 (by decide)
private theorem block2 : Covers 2 3 :=
  block 2 3 4 5 (by decide) (by decide) prime41 (by decide)
private theorem block3 : Covers 4 6 :=
  block 4 6 7 8 (by decide) (by decide) prime113 (by decide)
private theorem block4 : Covers 7 13 :=
  block 7 13 14 15 (by decide) (by decide) prime421 (by decide)
private theorem block5 : Covers 14 25 :=
  block 14 25 26 31 (by decide) (by decide) prime1637 (by decide)
private theorem block6 : Covers 26 49 :=
  block 26 49 50 51 (by decide) (by decide) prime5101 (by decide)
private theorem block7 : Covers 50 99 :=
  block 50 99 100 101 (by decide) (by decide) prime20201 (by decide)
private theorem block8 : Covers 100 198 :=
  block 100 198 199 200 (by decide) (by decide) prime79601 (by decide)
private theorem block9 : Covers 199 396 :=
  block 199 396 397 400 (by decide) (by decide) prime317609 (by decide)
private theorem block10 : Covers 397 793 :=
  block 397 793 794 795 (by decide) (by decide) prime1262461 (by decide)
private theorem block11 : Covers 794 1585 :=
  block 794 1585 1586 1589 (by decide) (by decide) prime5040317 (by decide)
private theorem block12 : Covers 1586 3169 :=
  block 1586 3169 3170 3171 (by decide) (by decide) prime20104141 (by decide)
private theorem block13 : Covers 3170 6331 :=
  block 3170 6331 6332 6335 (by decide) (by decide) prime80226449 (by decide)
private theorem block14 : Covers 6332 12659 :=
  block 6332 12659 12660 12667 (by decide) (by decide) prime320728489 (by decide)
private theorem block15 : Covers 12660 25313 :=
  block 12660 25313 25314 25325 (by decide) (by decide) prime1282154221 (by decide)
private theorem block16 : Covers 25314 50624 :=
  block 25314 50624 50625 50632 (by decide) (by decide) prime5126490049 (by decide)
private theorem block17 : Covers 50625 101245 :=
  block 50625 101245 101246 101249 (by decide) (by decide) prime20502112517 (by decide)
private theorem block18 : Covers 101246 202491 :=
  block 101246 202491 202492 202493 (by decide) (by decide) prime82006425113 (by decide)
private theorem block19 : Covers 202492 404981 :=
  block 202492 404981 404982 404983 (by decide) (by decide) prime328021650613 (by decide)
private theorem block20 : Covers 404982 809958 :=
  block 404982 809958 809959 809966 (by decide) (by decide) prime1312078502837 (by decide)
private theorem block21 : Covers 809959 1619914 :=
  block 809959 1619914 1619915 1619918 (by decide) (by decide) prime5248258933949 (by decide)
private theorem block22 : Covers 1619915 3239826 :=
  block 1619915 3239826 3239827 3239828 (by decide) (by decide) prime20992964459513 (by decide)
private theorem block23 : Covers 3239827 6479648 :=
  block 3239827 6479648 6479649 6479656 (by decide) (by decide) prime83971793041537 (by decide)
private theorem block24 : Covers 6479649 12959295 :=
  block 6479649 12959295 12959296 12959299 (by decide) (by decide) prime335886783387017 (by decide)
private theorem block25 : Covers 12959296 25918591 :=
  block 12959296 25918591 25918592 25918593 (by decide) (by decide) prime1343546874362113 (by decide)
private theorem block26 : Covers 25918592 51837181 :=
  block 25918592 51837181 51837182 51837183 (by decide) (by decide) prime5374186979076613 (by decide)
private theorem block27 : Covers 51837182 103674363 :=
  block 51837182 103674363 103674364 103674365 (by decide) (by decide) prime21496747708957721 (by decide)
private theorem block28 : Covers 103674364 207348725 :=
  block 103674364 207348725 207348726 207348731 (by decide) (by decide) prime85986990421133437 (by decide)
private theorem block29 : Covers 207348726 414697445 :=
  block 207348726 414697445 414697446 414697459 (by decide) (by decide) prime343947954219979597 (by decide)
private theorem block30 : Covers 414697446 829394891 :=
  block 414697446 829394891 829394892 829394893 (by decide) (by decide) prime1375791775410173113 (by decide)
private theorem block31 : Covers 829394892 1658789781 :=
  block 829394892 1658789781 1658789782 1658789785 (by decide) (by decide) prime5503167091687953749 (by decide)
private theorem block32 : Covers 1658789782 3317579559 :=
  block 1658789782 3317579559 3317579560 3317579561 (by decide) (by decide) prime22012668280494746321 (by decide)
private theorem block33 : Covers 3317579560 6635159109 :=
  block 3317579560 6635159109 6635159110 6635159119 (by decide) (by decide) prime88050672949464848261 (by decide)
private theorem block34 : Covers 6635159110 13270318213 :=
  block 6635159110 13270318213 13270318214 13270318221 (by decide) (by decide) prime352202691187424754637 (by decide)
private theorem block35 : Covers 13270318214 26540636426 :=
  block 13270318214 26540636426 26540636427 26540636428 (by decide) (by decide) prime1408810763953479925513 (by decide)
private theorem block36 : Covers 26540636427 53081272846 :=
  block 26540636427 53081272846 53081272847 53081272848 (by decide) (by decide) prime5635243054221481516513 (by decide)
private theorem block37 : Covers 53081272847 106162545686 :=
  block 53081272847 106162545686 106162545687 106162545688 (by decide) (by decide) prime22540972213701049695313 (by decide)
private theorem block38 : Covers 106162545687 212325091366 :=
  block 106162545687 212325091366 212325091367 212325091372 (by decide) (by decide) prime90163888850133046771073 (by decide)
private theorem block39 : Covers 212325091367 424650182729 :=
  block 212325091367 424650182729 424650182730 424650182737 (by decide) (by decide) prime360655555391189883064069 (by decide)
private theorem block40 : Covers 424650182730 849300365458 :=
  block 424650182730 849300365458 849300365459 849300365460 (by decide) (by decide) prime1442622221539280521292281 (by decide)
private theorem block41 : Covers 849300365459 1698600730915 :=
  block 849300365459 1698600730915 1698600730916 1698600730919 (by decide) (by decide) prime5770488886146930480783617 (by decide)
private theorem block42 : Covers 1698600730916 3397201461829 :=
  block 1698600730916 3397201461829 3397201461830 3397201461831 (by decide) (by decide) prime23081955544526572296821461 (by decide)
private theorem block43 : Covers 3397201461830 6794402923658 :=
  block 3397201461830 6794402923658 6794402923659 6794402923660 (by decide) (by decide) prime92327822178065522769743881 (by decide)
private theorem block44 : Covers 6794402923659 13588805847311 :=
  block 6794402923659 13588805847311 13588805847312 13588805847317 (by decide) (by decide) prime369311288712017492573723833 (by decide)
private theorem block45 : Covers 13588805847312 27177611694614 :=
  block 13588805847312 27177611694614 27177611694615 27177611694628 (by decide) (by decide) prime1477245154847254641944056609 (by decide)
private theorem block46 : Covers 27177611694615 54355223389222 :=
  block 27177611694615 54355223389222 54355223389223 54355223389228 (by decide) (by decide) prime5908980619385213702138979713 (by decide)
private theorem block47 : Covers 54355223389223 108710446778444 :=
  block 54355223389223 108710446778444 108710446778445 108710446778446 (by decide) (by decide) prime23635922477538463178726792941 (by decide)
private theorem block48 : Covers 108710446778445 217420893556886 :=
  block 108710446778445 217420893556886 217420893556887 217420893556888 (by decide) (by decide) prime94543689910150808822397375313 (by decide)
private theorem block49 : Covers 217420893556887 434841787113769 :=
  block 217420893556887 434841787113769 434841787113770 434841787113777 (by decide) (by decide) prime378174759640600626238866818629 (by decide)
private theorem block50 : Covers 434841787113770 869683574227537 :=
  block 434841787113770 869683574227537 869683574227538 869683574227543 (by decide) (by decide) prime1512699038562379893182537358293 (by decide)
private theorem block51 : Covers 869683574227538 1739367148455070 :=
  block 869683574227538 1739367148455070 1739367148455071 1739367148455074 (by decide) (by decide) prime6050796154249460434247101960517 (by decide)
private theorem block52 : Covers 1739367148455071 3478734296910138 :=
  block 1739367148455071 3478734296910138 3478734296910139 3478734296910144 (by decide) (by decide) prime24203184616997793034708251100057 (by decide)
private theorem block53 : Covers 3478734296910139 6957468593820275 :=
  block 3478734296910139 6957468593820275 6957468593820276 6957468593820281 (by decide) (by decide) prime96812738467991046904398315635137 (by decide)
private theorem block54 : Covers 6957468593820276 13914937187640550 :=
  block 6957468593820276 13914937187640550 13914937187640551 13914937187640554 (by decide) (by decide) prime387250953871963937148723885010517 (by decide)
private theorem block55 : Covers 13914937187640551 27829874375281096 :=
  block 13914937187640551 27829874375281096 27829874375281097 27829874375281100 (by decide) (by decide) prime1549003815487855025018161782733409 (by decide)
private theorem block56 : Covers 27829874375281097 55659748750562189 :=
  block 27829874375281097 55659748750562189 55659748750562190 55659748750562191 (by decide) (by decide) prime6196015261951418652919179616316581 (by decide)
private theorem block57 : Covers 55659748750562190 111319497501124374 :=
  block 55659748750562190 111319497501124374 111319497501124375 111319497501124384 (by decide) (by decide) prime24784061047805673943759733458520081 (by decide)
private theorem block58 : Covers 111319497501124375 222638995002248744 :=
  block 111319497501124375 222638995002248744 222638995002248745 222638995002248752 (by decide) (by decide) prime99136244191222686424201143739632529 (by decide)
private theorem block59 : Covers 222638995002248745 445277990004497488 :=
  block 222638995002248745 445277990004497488 445277990004497489 445277990004497490 (by decide) (by decide) prime396544976764890732338464874823605221 (by decide)
private theorem block60 : Covers 445277990004497489 890555980008994975 :=
  block 445277990004497489 890555980008994975 890555980008994976 890555980008994979 (by decide) (by decide) prime1586179907059562924010523619240451017 (by decide)
private theorem block61 : Covers 890555980008994976 1781111960017989944 :=
  block 890555980008994976 1781111960017989944 1781111960017989945 1781111960017989946 (by decide) (by decide) prime6344719628238251628359839996278185941 (by decide)

/-- A finite certified range using a single prime witness throughout each interval. -/
theorem checked_range (n : ℕ) (hn : n ≤ 1000000000000000000) :
    ∃ x y : ℕ, n < x ∧ n < y ∧ Nat.Prime (x^2+y^2) ∧ x^2+y^2 ≤ 2*(2*n+1)^2 := by
  have certified : Covers 0 1781111960017989944 := (append (append (append (append (append block0 (append block1 block2)) (append (append block3 block4) (append block5 block6))) (append (append (append block7 block8) (append block9 block10)) (append (append block11 block12) (append block13 block14)))) (append (append (append (append block15 block16) (append block17 block18)) (append (append block19 block20) (append block21 block22))) (append (append (append block23 block24) (append block25 block26)) (append (append block27 block28) (append block29 block30))))) (append (append (append (append block31 (append block32 block33)) (append (append block34 block35) (append block36 block37))) (append (append (append block38 block39) (append block40 block41)) (append (append block42 block43) (append block44 block45)))) (append (append (append (append block46 block47) (append block48 block49)) (append (append block50 block51) (append block52 block53))) (append (append (append block54 block55) (append block56 block57)) (append (append block58 block59) (append block60 block61))))))
  exact certified n (Nat.zero_le _) (hn.trans (by decide))

end GaussianSquares

theorem OMA.solution : OMA.R_oeis_a263979_R1.H1 := GaussianSquares.checked_range
