import OMAReductions.R_oeis_a371916_R1

-- Credit: @Aranduil
-- Extends Brean0’s 36-step rational prefix-cover method with a 32-step Lean certificate.
-- Source: https://github.com/Brean0/open-math-agents/blob/7db838e587a40bcdafbb620715325a209628c19f/research/a371916/modular/Prefix.md

namespace OMA.DecimalTetranacci
open OMA.S_oeis_a371916

private structure V where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
deriving DecidableEq

private def dot (v x : V) := v.a*x.a + v.b*x.b + v.c*x.c + v.d*x.d
private def times (m : ℕ) (v : V) : V := ⟨m*v.a,m*v.b,m*v.c,m*v.d⟩
private def below (u v : V) : Prop := u.a≤v.a ∧ u.b≤v.b ∧ u.c≤v.c ∧ u.d≤v.d
private instance (u v : V) : Decidable (below u v) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))
private def nextCoeff (v : V) : V := ⟨v.d,v.a+v.d,v.b+v.d,v.c+v.d⟩
private def coeff : ℕ → V
  | 0 => ⟨1,0,0,0⟩
  | n+1 => nextCoeff (coeff n)
private def value (n : ℕ) (x : V) := dot (coeff n) x

private lemma dot_times (m : ℕ) (v x : V) : dot (times m v) x = m*dot v x := by
  simp [dot,times];ring
private lemma dot_mono {u v : V} (h : below u v) (x : V) : dot u x ≤ dot v x := by
  obtain ⟨a,b,c,d⟩ := h
  unfold dot
  gcongr

private lemma value_step (n : ℕ) (x : V) :
    value (n+4) x = value n x + value (n+1) x + value (n+2) x + value (n+3) x := by
  simp [value,coeff,nextCoeff,dot]
  ring

/-- An interval whose common decimal prefix ends in zero forces a genuine zero digit. -/
private lemma contains_zero (p j k n : ℕ) (hp : 0 < p)
    (low : (p*10^(j+1))*10^k ≤ n)
    (high : n < (p*10^(j+1)+10^j)*10^k) : 0 ∈ Nat.digits 10 n := by
  have div : n / 10^(j+k)=p*10 := Nat.div_eq_of_lt_le (by
    convert low using 1
    ring_nf) (by
    convert high using 1
    ring_nf)
  have read := Nat.self_div_pow_eq_ofDigits_drop (j+k) n (by decide : 2≤10)
  rw [div] at read
  generalize he : (Nat.digits 10 n).drop (j+k) = xs at read
  cases xs with
  | nil => simp at read;omega
  | cons h t =>
    have hh : h ∈ Nat.digits 10 n := List.mem_of_mem_drop (by rw [he];simp)
    have small := Nat.digits_lt_base (by decide : 1<10) hh
    simp only [Nat.ofDigits_cons] at read
    have hz : h=0 := by omega
    rwa [hz] at hh

private structure Row where
  index : ℕ
  front : ℕ
  place : ℕ
  num : ℕ
  den : ℕ
deriving DecidableEq
private def leftEdge (r : Row) := r.front*10^(r.place+1)
private def rightEdge (r : Row) := leftEdge r + 10^r.place

/-- Endpoints are rational numbers stored as numerator and denominator. -/
private def valid (l d : ℕ) : List Row → Bool
  | [] => decide (1000000*d ≤ l)
  | r :: rs => decide (4≤r.index ∧ r.index≤35 ∧ 0<r.front ∧ 0<r.num ∧
        below (times (leftEdge r*d) (coeff 22)) (times l (coeff r.index)) ∧
        below (times r.num (coeff r.index)) (times (rightEdge r*r.den) (coeff 22))) &&
      valid r.num r.den rs

private lemma cover (xs : List Row) (x : V) (k l d : ℕ)
    (hl : 0 < l) (low : l*10^k ≤ d*value 22 x)
    (high : value 22 x < 1000000*10^k) (ok : valid l d xs = true) :
    ∃ n : ℕ, 4≤n ∧ n≤35 ∧ 0 ∈ Nat.digits 10 (value n x) := by
  induction xs generalizing l d with
  | nil =>
    have last : 1000000*d≤l := by simpa [valid] using ok
    have hd : 0<d := by
      by_contra! h
      have hp : 0<l*10^k := by positivity
      simp [show d=0 by omega] at low
      omega
    have h₁ := Nat.mul_le_mul_right (10^k) last
    have h₂ := Nat.mul_lt_mul_of_pos_left high hd
    nlinarith only [h₁,h₂,low]
  | cons r rs ih =>
    simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨from4,to35,pref,hnum,lo,hi⟩,rest⟩ := ok
    by_cases inrow : r.den*value 22 x < r.num*10^k
    · refine ⟨r.index,from4,to35,contains_zero r.front r.place k (value r.index x) pref ?_ ?_⟩
      · change leftEdge r * 10^k ≤ value r.index x
        have h := dot_mono lo x
        simp only [dot_times] at h
        apply Nat.le_of_mul_le_mul_left (c:=l) _ hl
        calc
          l*(leftEdge r*10^k) = leftEdge r*(l*10^k) := by ring
          _ ≤ leftEdge r*(d*value 22 x) := Nat.mul_le_mul_left _ low
          _ = leftEdge r*d*value 22 x := by ring
          _ ≤ l*value r.index x := h
      · change value r.index x < rightEdge r * 10^k
        have h := dot_mono hi x
        simp only [dot_times] at h
        have pos : 0<rightEdge r := by unfold rightEdge;positivity
        apply Nat.lt_of_mul_lt_mul_left (a:=r.num)
        calc
          r.num*value r.index x ≤ rightEdge r*r.den*value 22 x := h
          _ = rightEdge r*(r.den*value 22 x) := by ring
          _ < rightEdge r*(r.num*10^k) := Nat.mul_lt_mul_of_pos_left inrow pos
          _ = r.num*(rightEdge r*10^k) := by ring
    · exact ih _ _ hnum (Nat.le_of_not_gt inrow) rest

private def certificate : List Row := [
  ⟨22,1,4,110000,1⟩,
  ⟨31,4,6,4758952000000,42638573⟩,
  ⟨20,3,3,8177800,71⟩,
  ⟨34,3,7,654224000000,5552199⟩,
  ⟨28,6,5,177009800000,1488393⟩,
  ⟨35,6,7,35401960000000,294310711⟩,
  ⟨22,12,3,121000,1⟩,
  ⟨30,23,5,670315800000,5530117⟩,
  ⟨24,45,3,10469694400,86253⟩,
  ⟨29,12,5,1404471200000,11475879⟩,
  ⟨19,17,2,435616800,3557⟩,
  ⟨17,46,1,125983002,1027⟩,
  ⟨20,33,2,8731780,71⟩,
  ⟨11,9,0,124124,1⟩,
  ⟨27,33,4,192099160000,1544327⟩,
  ⟨18,9,2,446846400,3557⟩,
  ⟨34,33,6,698542400000,5552199⟩,
  ⟨25,9,4,10562552000,83129⟩,
  ⟨18,92,1,452247840,3557⟩,
  ⟨32,9,6,2640638000000,20547123⟩,
  ⟨16,25,1,291340720,2263⟩,
  ⟨15,13,1,100115440,773⟩,
  ⟨19,18,2,1383274400,10671⟩,
  ⟨14,68,0,100319472,773⟩,
  ⟨23,25,3,3641759000,27967⟩,
  ⟨22,13,3,131000,1⟩,
  ⟨26,18,4,210090320000,1602363⟩,
  ⟨21,68,2,2326313025,17722⟩,
  ⟨30,25,5,728351800000,5530117⟩,
  ⟨29,13,5,1520543200000,11475879⟩,
  ⟨10,5,0,6968691,52⟩,
  ⟨17,5,2,139373820,1027⟩,
  ⟨24,5,4,3946448000,28751⟩,
  ⟨11,1,1,150040,1⟩,
  ⟨32,1,7,3191980000000,20547123⟩,
  ⟨16,3,2,11607200,73⟩,
  ⟨30,3,6,899558000000,5530117⟩,
  ⟨24,6,4,14160784000,86253⟩,
  ⟨31,6,6,116072000000,698993⟩,
  ⟨18,12,2,594158400,3557⟩,
  ⟨26,23,4,12767920000,76303⟩,
  ⟨34,44,6,103409600000,616911⟩,
  ⟨25,12,4,14044712000,83129⟩,
  ⟨33,23,6,319198000000,1885993⟩,
  ⟨27,45,4,261742360000,1544327⟩,
  ⟨32,12,6,3511178000000,20547123⟩,
  ⟨22,17,3,171000,1⟩,
  ⟨20,46,2,12161180,71⟩,
  ⟨23,33,3,4802479000,27967⟩,
  ⟨14,9,1,134053920,773⟩,
  ⟨30,33,5,960495800000,5530117⟩,
  ⟨21,9,3,1554291375,8861⟩,
  ⟨14,92,0,135674352,773⟩,
  ⟨28,9,5,264063800000,1488393⟩,
  ⟨12,25,0,4795606,27⟩,
  ⟨35,9,7,52812760000000,294310711⟩,
  ⟨19,25,2,1918242400,10671⟩,
  ⟨18,13,2,643262400,3557⟩,
  ⟨22,18,3,181000,1⟩,
  ⟨17,68,1,186105042,1027⟩,
  ⟨26,25,4,291340720000,1602363⟩,
  ⟨25,13,4,15205432000,83129⟩,
  ⟨29,18,5,2100903200000,11475879⟩,
  ⟨24,68,3,5269668800,28751⟩,
  ⟨33,25,6,7283518000000,39605853⟩,
  ⟨13,5,1,11614485,62⟩,
  ⟨20,5,3,13453800,71⟩,
  ⟨27,5,5,295983600000,1544327⟩,
  ⟨14,1,2,162043200,773⟩,
  ⟨35,1,8,63839600000000,294310711⟩,
  ⟨19,3,3,2369144000,10671⟩,
  ⟨33,3,7,8995580000000,39605853⟩,
  ⟨27,6,5,354019600000,1544327⟩,
  ⟨34,6,7,1287344000000,5552199⟩,
  ⟨21,12,3,2066695125,8861⟩,
  ⟨29,23,5,893754400000,3825293⟩,
  ⟨23,45,3,6543559000,27967⟩,
  ⟨28,12,5,351117800000,1488393⟩,
  ⟨18,17,2,839678400,3557⟩,
  ⟨16,46,1,535091920,2263⟩,
  ⟨19,33,2,2529634400,10671⟩,
  ⟨35,12,7,70223560000000,294310711⟩,
  ⟨10,9,0,956487,4⟩,
  ⟨26,33,4,384198320000,1602363⟩,
  ⟨17,9,2,19129740,79⟩,
  ⟨33,33,6,9604958000000,39605853⟩,
  ⟨24,9,4,21125104000,86253⟩,
  ⟨17,92,1,251692722,1027⟩,
  ⟨31,9,6,10562552000000,42638573⟩,
  ⟨15,25,1,191824240,773⟩,
  ⟨14,13,1,192978720,773⟩,
  ⟨18,18,2,888782400,3557⟩,
  ⟨13,68,0,31017507,124⟩,
  ⟨22,25,3,251000,1⟩,
  ⟨21,13,3,2237496375,8861⟩,
  ⟨25,18,4,21009032000,83129⟩,
  ⟨20,68,2,17964780,71⟩,
  ⟨29,25,5,2913407200000,11475879⟩,
  ⟨28,13,5,380135800000,1488393⟩,
  ⟨9,5,0,5919672,23⟩,
  ⟨16,5,2,591967200,2263⟩,
  ⟨23,5,4,7399590000,27967⟩,
  ⟨10,1,1,7515255,26⟩,
  ⟨31,1,7,12767920000000,42638573⟩,
  ⟨15,3,2,236914400,773⟩,
  ⟨29,3,6,3598232000000,11475879⟩,
  ⟨23,6,4,8850490000,27967⟩,
  ⟨30,6,6,1770098000000,5530117⟩,
  ⟨17,12,2,330671220,1027⟩,
  ⟨25,23,4,26812632000,83129⟩,
  ⟨33,44,6,609378000000,1885993⟩,
  ⟨24,12,4,28089424000,86253⟩,
  ⟨32,23,6,2234386000000,6849041⟩,
  ⟨26,45,4,523484720000,1602363⟩,
  ⟨31,12,6,14044712000000,42638573⟩,
  ⟨21,17,3,2920701375,8861⟩,
  ⟨19,46,2,3523146400,10671⟩,
  ⟨22,33,3,331000,1⟩,
  ⟨13,9,1,20723885,62⟩,
  ⟨29,33,5,3841983200000,11475879⟩,
  ⟨20,9,3,24005800,71⟩,
  ⟨13,92,0,41948787,124⟩,
  ⟨27,9,5,528127600000,1544327⟩,
  ⟨11,25,0,342364,1⟩,
  ⟨34,9,7,1920464000000,5552199⟩,
  ⟨18,25,2,1232510400,3557⟩,
  ⟨17,13,2,357999420,1027⟩,
  ⟨21,18,3,3091502625,8861⟩,
  ⟨16,68,1,790450320,2263⟩,
  ⟨25,25,4,29134072000,83129⟩,
  ⟨24,13,4,30410864000,86253⟩,
  ⟨28,18,5,525225800000,1488393⟩,
  ⟨23,68,3,9880629000,27967⟩,
  ⟨32,25,6,7283518000000,20547123⟩,
  ⟨12,5,1,3248020,9⟩,
  ⟨19,5,3,1299208000,3557⟩,
  ⟨26,5,5,197322400000,534121⟩,
  ⟨13,1,2,12525425,31⟩,
  ⟨34,1,8,2321440000000,5552199⟩,
  ⟨18,3,3,1522224000,3557⟩,
  ⟨32,3,7,8995580000000,20547123⟩,
  ⟨26,6,5,708039200000,1602363⟩,
  ⟨33,6,7,17700980000000,39605853⟩,
  ⟨20,12,3,31919800,71⟩,
  ⟨28,23,5,223438600000,496131⟩,
  ⟨22,45,3,451000,1⟩,
  ⟨27,12,5,702235600000,1544327⟩,
  ⟨35,23,7,134063160000000,294310711⟩,
  ⟨29,45,5,5234847200000,11475879⟩,
  ⟨34,12,7,2553584000000,5552199⟩,
  ⟨24,17,4,13232208000,28751⟩,
  ⟨22,46,3,461000,1⟩,
  ⟨25,33,4,38419832000,83129⟩,
  ⟨16,9,2,1056255200,2263⟩,
  ⟨32,33,6,9604958000000,20547123⟩,
  ⟨23,9,4,13203190000,27967⟩,
  ⟨16,92,1,1069023120,2263⟩,
  ⟨30,9,6,2640638000000,5530117⟩,
  ⟨14,25,1,369753120,773⟩,
  ⟨13,13,1,29833285,62⟩,
  ⟨17,18,2,494640420,1027⟩,
  ⟨12,68,0,4337062,9⟩,
  ⟨21,25,3,4287111375,8861⟩,
  ⟨20,13,3,34557800,71⟩,
  ⟨24,18,4,42018064000,86253⟩,
  ⟨19,68,2,1734824800,3557⟩,
  ⟨28,25,5,728351800000,1488393⟩,
  ⟨27,13,5,760271600000,1544327⟩,
  ⟨31,18,6,21009032000000,42638573⟩,
  ⟨26,68,4,263483440000,534121⟩,
  ⟨35,25,7,145670360000000,294310711⟩,
  ⟨15,5,2,389762400,773⟩,
  ⟨22,5,4,510000,1⟩,
  ⟨9,1,1,12767920,23⟩,
  ⟨30,1,7,3191980000000,5530117⟩,
  ⟨14,3,2,456667200,773⟩,
  ⟨28,3,6,899558000000,1488393⟩,
  ⟨35,3,8,179911600000000,294310711⟩,
  ⟨29,6,6,7080392000000,11475879⟩,
  ⟨16,12,2,1404471200,2263⟩,
  ⟨24,23,4,17875088000,28751⟩,
  ⟨32,44,6,4265646000000,6849041⟩,
  ⟨23,12,4,17555890000,27967⟩,
  ⟨31,23,6,26812632000000,42638573⟩,
  ⟨25,45,4,52348472000,83129⟩,
  ⟨30,12,6,3511178000000,5530117⟩,
  ⟨20,17,3,45109800,71⟩,
  ⟨18,46,2,2263694400,3557⟩,
  ⟨21,33,3,5653521375,8861⟩,
  ⟨12,9,1,17386460,27⟩,
  ⟨28,33,5,960495800000,1488393⟩,
  ⟨19,9,3,6954584000,10671⟩,
  ⟨35,33,7,192099160000000,294310711⟩,
  ⟨26,9,5,150893600000,228909⟩,
  ⟨19,92,2,2346216800,3557⟩,
  ⟨33,9,7,3772340000000,5657979⟩,
  ⟨17,25,2,685937820,1027⟩,
  ⟨16,13,2,1520543200,2263⟩,
  ⟨20,18,3,47747800,71⟩,
  ⟨15,68,1,520447440,773⟩,
  ⟨24,25,4,58268144000,86253⟩,
  ⟨23,13,4,19006790000,27967⟩,
  ⟨27,18,5,1050451600000,1544327⟩,
  ⟨22,68,3,681000,1⟩,
  ⟨31,25,6,29134072000000,42638573⟩,
  ⟨11,5,1,695640,1⟩,
  ⟨18,5,3,2504304000,3557⟩,
  ⟨25,5,5,59196720000,83129⟩,
  ⟨12,1,2,21016600,27⟩,
  ⟨33,1,8,31919800000000,39605853⟩,
  ⟨17,3,3,847174200,1027⟩,
  ⟨31,3,7,35982320000000,42638573⟩,
  ⟨25,6,5,70803920000,83129⟩,
  ⟨32,6,7,17700980000000,20547123⟩,
  ⟨19,12,3,9247304000,10671⟩,
  ⟨27,23,5,1340631600000,1544327⟩,
  ⟨35,44,7,255938760000000,294310711⟩,
  ⟨26,12,5,1404471200000,1602363⟩,
  ⟨34,23,7,1625008000000,1850733⟩,
  ⟨28,45,5,1308711800000,1488393⟩,
  ⟨33,12,7,35111780000000,39605853⟩,
  ⟨23,17,4,24810390000,27967⟩,
  ⟨21,46,3,7873937625,8861⟩,
  ⟨24,33,4,76839664000,86253⟩,
  ⟨15,9,2,695458400,773⟩,
  ⟨31,33,6,38419832000000,42638573⟩,
  ⟨22,9,4,910000,1⟩,
  ⟨22,91,3,911000,1⟩,
  ⟨29,9,6,10562552000000,11475879⟩,
  ⟨13,25,1,57161485,62⟩,
  ⟨12,13,1,25028860,27⟩,
  ⟨35,47,7,273349560000000,294310711⟩,
  ⟨30,177,5,5139087800000,5530117⟩,
  ⟨20,25,3,66213800,71⟩,
  ⟨19,13,3,10011544000,10671⟩,
  ⟨23,18,4,26261290000,27967⟩,
  ⟨18,68,2,3343982400,3557⟩,
  ⟨27,25,5,1456703600000,1544327⟩,
  ⟨26,13,5,1520543200000,1602363⟩,
  ⟨30,18,6,5252258000000,5530117⟩,
  ⟨25,68,4,79045032000,83129⟩,
  ⟨34,25,7,5297104000000,5552199⟩,
  ⟨14,5,2,751291200,773⟩,
  ⟨21,5,4,8710863750,8861⟩,
  ⟨8,1,1,1050830,1⟩
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private lemma audited : valid 100000 1 certificate = true := by decide +kernel

private lemma ordinary_forced (x : V)
    (hp : 0<x.a ∧ 0<x.b ∧ 0<x.c ∧ 0<x.d) :
    ∃ n : ℕ, 4≤n ∧ n≤35 ∧ 0 ∈ Nat.digits 10 (value n x) := by
  have ref : coeff 22 = ⟨76424,116072,136641,147312⟩ := by decide
  have S : 100000≤value 22 x := by
    obtain ⟨_,_,_,d⟩ := hp
    simp only [value,ref,dot]
    omega
  let t := Nat.log 10 (value 22 x)
  have ht : 5 ≤ t := Nat.le_log_of_pow_le (by decide : 1<10) S
  let k := t-5
  have logeq : t=k+5 := by dsimp [k];omega
  have h₁ := Nat.pow_log_le_self 10 (show value 22 x ≠ 0 by omega)
  have h₂ := Nat.lt_pow_succ_log_self (by decide : 1<10) (value 22 x)
  change 10^t ≤ value 22 x at h₁
  change value 22 x < 10^(t+1) at h₂
  rw [logeq,pow_add] at h₁
  rw [show t+1=k+6 by omega,pow_add] at h₂
  apply cover certificate x k 100000 1 (by decide) _ _ audited
  · simpa only [one_mul,show (10:ℕ)^5=100000 by decide, Nat.mul_comm] using h₁
  · simpa only [show (10:ℕ)^6=1000000 by decide,Nat.mul_comm] using h₂

private lemma compressed_positive {s : ℕ} (hs : 0<s) : 0<zeroless s := by
  let ds := Nat.digits 10 s
  have hne : ds ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr (by omega)
  have last : ds.getLast hne ≠ 0 := Nat.getLast_digit_ne_zero 10 (by omega)
  have mem : ds.getLast hne ∈ ds.filter (· ≠ 0) := by
    simp [ds.getLast_mem hne,last]
  by_contra! h
  have hz : zeroless s=0 := by omega
  exact last (Nat.digits_zero_of_eq_zero (by decide : (10:ℕ)≠0) hz _ mem)

private lemma term_pos (n : ℕ) : 0<a n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 | 1 | 2 | 3 => decide
    | m+4 =>
      apply compressed_positive
      have := ih m (by omega)
      omega

private def raw (n : ℕ) := a n+a (n+1)+a (n+2)+a (n+3)

private lemma retained {s : ℕ} (h : 0 ∉ Nat.digits 10 s) : zeroless s = s := by
  unfold zeroless
  rw [show (Nat.digits 10 s).filter (· ≠ 0) = Nat.digits 10 s from
    List.filter_eq_self.mpr fun d hd => by
      have e : d≠0 := by rintro rfl;exact h hd
      simp [e], Nat.ofDigits_digits]

/-- Every length-32 block of actual additions has a sum containing a decimal zero. -/
theorem forced_decimal_zero (n : ℕ) :
    ∃ j : ℕ, j<32 ∧ 0 ∈ Nat.digits 10 (a (n+j)+a (n+j+1)+a (n+j+2)+a (n+j+3)) := by
  change ∃ j : ℕ, j<32 ∧ 0 ∈ Nat.digits 10 (raw (n+j))
  by_contra! no
  let x : V := ⟨a n,a (n+1),a (n+2),a (n+3)⟩
  have hp : 0<x.a ∧ 0<x.b ∧ 0<x.c ∧ 0<x.d :=
    ⟨term_pos _,term_pos _,term_pos _,term_pos _⟩
  have lin (i : ℕ) : i≤35 → a (n+i)=value i x := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      intro hi
      by_cases small : i<4
      · interval_cases i <;> simp [value,coeff,nextCoeff,dot,x]
      · obtain ⟨j,rfl⟩ : ∃ j, i=j+4 := ⟨i-4,by omega⟩
        rw [value_step]
        change zeroless (raw (n+j)) = _
        rw [retained (no j (by omega))]
        unfold raw
        simp only [Nat.add_assoc]
        rw [ih j (by omega) (by omega),ih (j+1) (by omega) (by omega),
          ih (j+2) (by omega) (by omega),ih (j+3) (by omega) (by omega)]
  obtain ⟨i,lo,hi,hz⟩ := ordinary_forced x hp
  obtain ⟨j,rfl⟩ : ∃ j,i=j+4 := ⟨i-4,by omega⟩
  rw [value_step,← lin j (by omega),←lin (j+1) (by omega),←lin (j+2) (by omega),
    ←lin (j+3) (by omega)] at hz
  exact no j (by omega) hz

end OMA.DecimalTetranacci

theorem OMA.solution : OMA.R_oeis_a371916_R1.H2 := OMA.DecimalTetranacci.forced_decimal_zero
