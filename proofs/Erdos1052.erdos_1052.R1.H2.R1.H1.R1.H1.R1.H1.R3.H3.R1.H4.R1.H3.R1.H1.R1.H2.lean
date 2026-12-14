import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R3_H3_R1_H4_R1_H3_R1_H1_R1
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Data.List.Basic

/- Original prime-forest proof and numerical certificate. Apache-2.0. -/

namespace S17FilterData

def force {α : Type} (n : Nat) (f : Nat → α) : α :=
  match n with
  | 0 => f 0
  | k+1 => f (k+1)

lemma force_eq {α : Type} (n : Nat) (f : Nat → α) : force n f = f n := by
  cases n <;> rfl

def moduli : List Nat := [
2216815995915207220389404772868255302597595346394157368230651531892382010177796321742917694933761166830884131255795693014841121771174694107717235136163437232693218786029480455155939759255043725887222399647789699107666592898923786517389418988275007301854964045244983483226278167887334839271567977025621829814937011011392075844039786821354129156633673358030752442005524762666132500095580428522276888343785965854170759671404741296190198645408199632763690149905444767866569154863931583926666290532383951819585292299497987781498988828603554098785612333073636047408310885314596473758585590623936113640057050107433825299896076615032716751622113091292772449147046133845858825169880487372776872236819674844169084685410409036624338063914305722616576243688563396545827583449205238602896953103460726209229769706826085919152895858795593942189806050093533973254167669355400904231163780390847365271739499415875439841697042954744135751982004411985248179872749082064242256077672371844114259468426246531060368910787462569238317441912159106291910647671133407260903909025252969055403349496328154995545542349810279075075973043354026613087254038231883728053721499730583034573528074946844933419576380084887414142818031065662371531882110001316840421223587496310487509723165798158260736998849969645809229060701287659130178963,
495810467574817649101445448320483004257933168090730155598685331780789741868942792806996408496907037169795313170254081165236290375838177520876649487800904111534595298240935013915258972722897524405514800356896610810446895896439854344941354867716185116293992378086156889367516480137792525995574550730559018990786866586377145045449474747097628672952414774032761285045823509182422255791352217183826797433087337323739737449878629709087621810836832468017386580838217307176103197762306271259381227972920786101303866310090559320495387988214764715530108540335781464126638808897114612725155734918765854869412922656394117695136324473201940086985624938141206675213136223881558712659592208702776078150281444340857388699875638942573986009220181508075046309282378990903743724748153450538738720952101446330333711787824289833933962584216308813982453904381440702296677176342929680622766884330734968026874210753372220029755823503402685422556876040769915939748442269076056747931790425307444434284286898356303755716743687241423488386434915887985685793965768202766321122204622028638445062434159757250306834079513888788344992132534760893385429315454363559847926803718989562673729040168082795764246590568560280684894980752661246170978805789548957777413843887565298155927549708074590589846281664287782597384990080838309,
23036556790446818978406570708826604831227155693050428420521010067450243610589143694162962511681342710983894444417763801055585704194345346763912304732905045169940586435837535870672403411453150502041538661010223337409267432374684059614264808410556452447646041326361360905744507027928252422021124352542184201715347965301675798422638186765207628241522286849188448371806498401209356704477212237986834187880578666822944914162360600411662236358901237550361281860875436389058015519048326778123819365735612870417080816152504602079331387190610386475959137146805330533932534074345864727894421196878842216929821835630198381495783979936439736265532047442876706917399961857606065012907282500223463263562299495838639756078202291027523568799468550945094886793767263593300748664657557775474580897413255952611288042825249780808440199158871612854238561793214709425771794216979764777499776779870877405693718314090957628791379082779130458840298009542901491370503770147029479599153689805103346954958697560394675505928626722661519340651848573191525210318688654957128491994115906148424823578989167468781776238169974387899956979452071030336018629434184999716954306919034094876368768923317101231251520580459252269439562215747868894002829005951305835270595309854101593515277169992668576323785587862418119456870598525463,
181448325425893927483435080887301233801610450637213335032841422029989822578758637309640722290186232221682921590621720353243474494854229173807680627217921968099565710273876196772477414154257951677830495729896516121829036122898877286277145998339541546180553769703160441556914482099941070218375119025601924959048430332720497047912184930876187780028275859355534287554913426334762555170191970494953380048116941645752243035006624031873326391962558917339314032464872292945266157326942049940369065612697091741703338667854922494838246998630900764145803210164677881307177135154852194315552740428562242190528193536125302853711311492147419232201244316109263570674487370557654654700966611375771070246827501585909624417957710614991023343175141996591767240490490186577249040198205152248128849558331372325953437482233063699485660272714069868822822293801199756113063581732460587680967866006328462817845799369320357986068460564717803765946154001659839636655816805932145529569489884280039449050781842808283507911728616082299712133373828006462999655793410240502506868503026796342962119572835311298382111104047871649499927883696482428618189058013931512515219381913679451874004160070279849413958176722636994725844478412378529560354771769518239159562945834710101122237439329121536595857891630198653554686672291702402629,
62490884628936062585876255818307221260351001565448291136473797222733256794403945924278548363780282833898230746602626119424638838641452452753595276419615564945273678594291677324324971966692419169528967487140339359942106714852938631854924874904025306411310501157127221034310814187489860252921529301744331216382508327088291873614006775252821731141884108367769449019732151966080094616495325887933142825836512041764827226414796602935994563148109645245278374002030804238121051810812184388337855012080918628749436980384182774774580059242035724154469402049745275402588544760737511099259460039226507855318410423786851586299629174113173098350328894287150743327612866597153960500217130375863387659911219496031121015966127699558361751142792368435277057427775873643535166951285125802586739209611547633789596301249920963054910195836616623795788274942013916167752928515887771130820896289283770798281573455919764610381260086147027686867984479727341573515810961468877425053324746195871538473384127327890184667596928747550280745627280079984598922895679671194617770421207971207422383149240082282691882208653719556390711411537803640459076475455563513141140495715529379144837948288913316995913526164544605653032353521461483013719487322944399359926387360083069768188838917517450292173125580306094470368392883975788459,
334747568665329556079697349375603799399590580905359771941096786749139361306197759588496961449337180887457498667937584728797851143543330869121972917621800244621439744092795225361560538848761635307585422060545784874596000862726437539254719528392984247431923310314840778378696015305534765689929640583415858646931688943212575325661901700590571195524933342728013487955764034302052641781498586207954946713739999057967754195481607482502514904680962858951216332566158055349645797803031082178351551025918390448657669240266716434213247573196192102486339891441273520501646134365539883971347070487198173509363249150394146969130818055788348053138367560458210000988679257833755992705219303633194104481298913681481037227543593040653165375286459410980230294201914558103937797620825427496217949497125237686553627793554803677440270323612198129925116002575872755002616224560873777295063163817309492894882674315272260284908107671508014368206086910950010969790431633225256650466543259411103184809793768317393772959894872069997557380055725154582830962851949307464793098934405873651825184067128382388928441509970292542194489785666072110269579650937728483986726473292025777741267538193251047715939811673864991541186943745209195754175591449698874786838715684702749625649651657358512937099639839128392068967685733173718313,
12099111081231988124201079213808953925708118730972182493187235359496911353885186475743440162146667765036145668938797995303647039228548016227578457671616005852238171689864278618912260449114158060286509403246911605195191785565652109882885100569045710541845475969798025836123869249606756626045942136338993482578419881491534092562537707943471487933563337932447681314647229345462720106280400470892582935291763624161593386329455737973521690950418708984019506427358641035951557164376816557958640241077786182158982724632984909518319741727278505668924009040857566544486466794653744879680803054460021930951291587759442785103161398422655530446083587308547358091363382590701612852421739446208702422860202055392308553421176354654100032364932393081715427056409450490220059090135246148222015485582914528767265349130284263843312820314689533583680530461971938013844924747800059491503815673370683878785435125626040972372925900023223809262645932220413894765861391870604381908663317907066111017828421515931844946853138202181118498170639756109099098751611184659781655545142879420306180970329516020611687391048290056253808238572515914530062535791585290356077913840343193049182525633546381919197596822664010030709459325685916320529141651915224744944024395934747626378148498595077626038950169025461428306839132559051729903]

def passMod (P x : Nat) : Bool :=
  force (Nat.gcd x P) fun g => Bool.or (Nat.beq g 1) (Nat.beq g x)

lemma passMod_true (P : Nat) {x : Nat} (hx : x.Prime) : passMod P x = true := by
  unfold passMod
  rw [force_eq]
  rcases (Nat.dvd_prime hx).mp (Nat.gcd_dvd_left x P) with h | h
  · rw [h]; simp
  · rw [h]; simp

def primePass (x : Nat) : Bool :=
  Bool.and (Nat.ble 2 x)
    (Bool.and
      ([2,3,5,7,11,13,17,19,23,29,31,37,41].all fun p =>
        Bool.or (Bool.not (Nat.beq (Nat.mod x p) 0)) (Nat.beq x p))
      (moduli.all (fun P => passMod P x)))

theorem primePass_true {x : Nat} (hx : x.Prime) : primePass x = true := by
  have passes (p : Nat) (hp : 2 ≤ p) :
      Bool.or (Bool.not (Nat.beq (Nat.mod x p) 0)) (Nat.beq x p) = true := by
    rw [Bool.or_eq_true]
    by_cases hd : p ∣ x
    · right
      have hpp : p = 1 ∨ p = x := (Nat.dvd_prime hx).mp hd
      have hxp : x = p := (hpp.resolve_left (by omega)).symm
      rw [hxp]
      exact Nat.beq_refl p
    · left
      have hb : Nat.beq (Nat.mod x p) 0 = false := Bool.of_not_eq_true (by
        intro h
        exact hd (Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true h)))
      rw [hb]
      rfl
  rw [primePass, Bool.and_eq_true]
  refine ⟨Nat.ble_eq_true_of_le hx.two_le, ?_⟩
  rw [Bool.and_eq_true]
  constructor
  · apply List.all_eq_true.mpr
    intro p hp
    apply passes
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    omega
  · exact List.all_eq_true.mpr (fun P _ => passMod_true P hx)
end S17FilterData

namespace S17FastLog

def fastLog (n : Nat) : Nat := n.log2

theorem fastLog_eq (n : Nat) : fastLog n = n.log2 := by
  rfl

end S17FastLog

namespace Seed17Search

def force {α : Type} (n : Nat) (f : Nat → α) : α :=
  match n with
  | 0 => f 0
  | k+1 => f (k+1)

@[simp] theorem force_eq {α : Type} (n : Nat) (f : Nat → α) : force n f = f n := by
  cases n <;> rfl

def primePass (x : Nat) : Bool := S17FilterData.primePass x

def charge (x : Nat) : Nat := if x % 3 == 2 || x % 8 == 3 then 1 else 0

def potential (c : Nat) (rts : List Nat) : Nat := c + (rts.map charge).sum

def prod (l : List Nat) : Nat := l.foldl (· * ·) 1

def numerator (rts : List Nat) (L : Nat) : Nat :=
  prod (rts.map fun r => max L (2*r-1) + 1)

def denominator (rts : List Nat) (L : Nat) : Nat :=
  prod (rts.map fun r => max L (2*r-1) - 1)

def tailOK (rts : List Nat) (c n d L : Nat) : Bool :=
  let P := 2^(S17FastLog.fastLog L + 1)
  n * P * numerator rts L * (L+1)^c * (256*2^80) ≤
    d * (P-4) * denominator rts L * (L-1)^c * (459*2^80-256)

def predictAux (k n d L : Nat) : Nat → Nat → Option Nat
  | 0, _ => none
  | fuel + 1, P =>
    force P fun P =>
    force ((459*2^80-256)*d*(P-4) - (256*2^80)*n*P) fun g =>
    if g == 0 then predictAux k n d L fuel (2*P) else
    force ((2*k*(459*2^80-256)*d*(P-4)+g-1)/g-1) fun raw =>
    force (max L (max (P/2) raw)) fun X =>
    if X < P then some X else predictAux k n d L fuel (2*P)

def upper (rts : List Nat) (c n d : Nat) (fuel L : Nat) : Option Nat :=
  force (L/2) fun L =>
  force ((459*2^80-256)*d - (256*2^80)*n) fun gap =>
  force (2 ^ (Nat.log2 (max L (4*(459*2^80-256)*d/gap+1)) + 1)) fun P =>
  predictAux (rts.length+c) n d L fuel P

def refineUpper (_rts : List Nat) (_c _n _d _fuel _lo hi : Nat) : Nat := hi

def subsets (bound : Nat) : List Nat → Nat → List Nat → List (Nat × List Nat)
  | [], D, S => [(D,S)]
  | r::rs, D, S =>
    force D fun D =>
    subsets bound rs D S ++
      if 2*D*r ≤ bound+1 then subsets bound rs (D*r) (r::S) else []

def candidates (rts : List Nat) (c L X : Nat) : List (Nat × Nat × List Nat) :=
  (subsets X rts 1 []).flatMap fun (D, S) =>
    (List.range (c+1)).flatMap fun j =>
      force (3^j*D) fun m =>
      force (S17FastLog.fastLog ((L+1)/m)) fun lo =>
      (List.range (S17FastLog.fastLog ((X+1)/m) + 1 - lo)).filterMap fun i =>
        force (lo+i) fun b =>
        force (2^b*m-1) fun q =>
        if b > 0 && L ≤ q && q ≤ X &&
            !([2,3,17,23,137,547].contains q) &&
            primePass q then some (q,j,S) else none

def run (required : Nat) : Nat → List Nat → Nat → Nat → Nat → Nat → Bool → Bool
  | 0, _, _, _, _, _, _ => false
  | fuel+1, rts, c, L, n, d, seen =>
    force n fun n => force d fun d => force L fun L =>
    if (!seen && required < L) || 459*d < 256*n then true else
    if (459*2^80-256)*d ≤ (256*2^80)*n then false else
    let base := L
    if tailOK rts c n d base then true else
    match upper rts c n d 100 (2*base) with
    | none => false
    | some hi =>
      force (refineUpper rts c n d 2 (max L (hi/2)) hi) fun X =>
      if X < L || !tailOK rts c n d X then false else
      let X := if seen then X else min X required
      (candidates rts c L X).all fun (q,j,S) =>
        let rts' := q :: rts.filter (fun r => !S.contains r)
        run required fuel rts' (c-j) (q+1) (n*(q+1)) (d*q) (seen || q == required)

end Seed17Search

namespace Seed17Forest

open Finset

structure Config (Q : Finset ℕ) : Prop where
  prime : ∀ p ∈ Q, p.Prime
  ne_two : ∀ p ∈ Q, p ≠ 2
  ne_three : ∀ p ∈ Q, p ≠ 3
  closure : ∀ x ∈ Q, ∀ q, q.Prime → q ≠ 2 → q ≠ 3 → q ∣ x + 1 → q ∈ Q
  no_square : ∀ q, q.Prime → q ≠ 2 → q ≠ 3 → ¬ q ^ 2 ∣ ∏ x ∈ Q, (x + 1)
  budget : ∑ x ∈ Q, (x + 1).factorization 3 ≤ 3

def below (Q : Finset ℕ) (L : ℕ) : Finset ℕ := Q.filter (fun x => x < L)

def kids (Q : Finset ℕ) (x : ℕ) : Finset ℕ := Q.filter (fun q => q ∣ x + 1)

def roots (Q : Finset ℕ) (L : ℕ) : Finset ℕ :=
  (below Q L).filter (fun r => ∀ p ∈ below Q L, ¬ r ∣ p + 1)

lemma mem_below {Q : Finset ℕ} {L x : ℕ} : x ∈ below Q L ↔ x ∈ Q ∧ x < L := by
  simp only [below, mem_filter]

lemma mem_kids {Q : Finset ℕ} {x q : ℕ} : q ∈ kids Q x ↔ q ∈ Q ∧ q ∣ x + 1 := by
  simp only [kids, mem_filter]

lemma mem_roots {Q : Finset ℕ} {L r : ℕ} : r ∈ roots Q L ↔
    (r ∈ Q ∧ r < L) ∧ ∀ p ∈ Q, p < L → ¬ r ∣ p + 1 := by
  simp only [roots, mem_filter, mem_below, and_imp]

lemma Config.odd {Q : Finset ℕ} (h : Config Q) {x : ℕ} (hx : x ∈ Q) : Odd x :=
  (h.prime x hx).odd_of_ne_two (h.ne_two x hx)

lemma Config.parent_unique {Q : Finset ℕ} (h : Config Q) {q x y : ℕ}
    (hq : q ∈ Q) (hx : x ∈ Q) (hy : y ∈ Q)
    (hqx : q ∣ x + 1) (hqy : q ∣ y + 1) : x = y := by
  by_contra hxy
  have hsub : ({x, y} : Finset ℕ) ⊆ Q := by
    intro z hz
    rcases mem_insert.mp hz with rfl | hz
    · exact hx
    · rw [mem_singleton.mp hz]; exact hy
  have hd : (x + 1) * (y + 1) ∣ ∏ p ∈ Q, (p + 1) := by
    simpa only [prod_pair hxy] using
      (prod_dvd_prod_of_subset {x, y} Q (fun p : ℕ => p + 1) hsub)
  exact h.no_square q (h.prime q hq) (h.ne_two q hq) (h.ne_three q hq)
    (by rw [pow_two]; exact (mul_dvd_mul hqx hqy).trans hd)

lemma Config.succ_eq {Q : Finset ℕ} (h : Config Q) {x : ℕ} (hx : x ∈ Q) :
    ∃ b, x + 1 = 2 ^ b * (3 ^ (x + 1).factorization 3 * ∏ q ∈ kids Q x, q) := by
  obtain ⟨b, m, hm, hxm0⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.succ_ne_zero x)
  have hxm : x + 1 = 2 ^ b * m := hxm0
  have hm0 : m ≠ 0 := by rintro rfl; simp at hm
  obtain ⟨j, m', h3m', hmm'⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm0 3 (by decide)
  have hm'0 : m' ≠ 0 := by rintro rfl; simp at hmm'; exact hm0 hmm'
  have hj : (x + 1).factorization 3 = j := by
    rw [hxm, hmm', Nat.factorization_mul (by positivity) (by positivity),
      Nat.factorization_mul (by positivity) hm'0, Nat.prime_two.factorization_pow,
      Nat.prime_three.factorization_pow]
    simp [Nat.factorization_eq_zero_of_not_dvd h3m']
  have hodd : ¬ 2 ∣ m' := by
    intro h2
    rw [← even_iff_two_dvd] at h2
    apply Nat.not_even_iff_odd.mpr hm
    rw [hmm']
    exact h2.mul_left _
  have hsq : Squarefree m' := by
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have hq2 : q ≠ 2 := by rintro rfl; exact hodd ((dvd_mul_right 2 2).trans hqq)
    have hq3 : q ≠ 3 := by rintro rfl; exact h3m' ((dvd_mul_right 3 3).trans hqq)
    apply h.no_square q hq hq2 hq3
    have hd : q ^ 2 ∣ x + 1 := by
      rw [pow_two, hxm, hmm']
      exact hqq.trans ((dvd_mul_left _ _).trans (dvd_mul_left _ _))
    exact hd.trans (dvd_prod_of_mem (fun p : ℕ => p + 1) hx)
  have hk : m'.primeFactors = kids Q x := by
    ext q
    rw [Nat.mem_primeFactors, mem_kids]
    constructor
    · rintro ⟨hq, hqm, _⟩
      have hq2 : q ≠ 2 := by rintro rfl; exact hodd hqm
      have hq3 : q ≠ 3 := by rintro rfl; exact h3m' hqm
      have hd : q ∣ x + 1 := by
        rw [hxm, hmm']
        exact hqm.trans ((dvd_mul_left _ _).trans (dvd_mul_left _ _))
      exact ⟨h.closure x hx q hq hq2 hq3 hd, hd⟩
    · rintro ⟨hqQ, hd⟩
      have hq := h.prime q hqQ
      refine ⟨hq, ?_, hm'0⟩
      rw [hxm, hmm'] at hd
      rcases hq.dvd_mul.mp hd with hd | hd
      · exact absurd ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp
          (hq.dvd_of_dvd_pow hd)) (h.ne_two q hqQ)
      · rcases hq.dvd_mul.mp hd with hd | hd
        · exact absurd ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp
            (hq.dvd_of_dvd_pow hd)) (h.ne_three q hqQ)
        · exact hd
  refine ⟨b, ?_⟩
  rw [hj, ← hk, Nat.prod_primeFactors_of_squarefree hsq, hxm, hmm']

lemma Config.succ_eq_pos {Q : Finset ℕ} (h : Config Q) {x : ℕ} (hx : x ∈ Q) :
    ∃ b, 0 < b ∧ x + 1 = 2 ^ b * (3 ^ (x + 1).factorization 3 * ∏ q ∈ kids Q x, q) := by
  obtain ⟨b, he⟩ := h.succ_eq hx
  refine ⟨b, ?_, he⟩
  by_contra hn
  have hb : b = 0 := by omega
  have h2 : 2 ∣ x + 1 := by
    obtain ⟨a, ha⟩ := h.odd hx
    exact ⟨a + 1, by omega⟩
  rw [he, hb, pow_zero, one_mul] at h2
  rcases Nat.prime_two.dvd_mul.mp h2 with h2 | h2
  · have h23 : 2 ∣ 3 := Nat.prime_two.dvd_of_dvd_pow h2
    norm_num at h23
  · obtain ⟨q, hq, h2q⟩ := (Nat.prime_two.prime.dvd_finsetProd_iff (fun q : ℕ => q)).mp h2
    have hqQ := (mem_kids.mp hq).1
    have heq := (Nat.prime_dvd_prime_iff_eq Nat.prime_two (h.prime q hqQ)).mp h2q
    exact h.ne_two q hqQ heq.symm

section step

variable {Q : Finset ℕ} (h : Config Q) {L x : ℕ}
    (hx : x ∈ Q) (hLx : L ≤ x) (hmin : ∀ y ∈ Q, L ≤ y → x ≤ y)

include h hx hLx hmin

lemma kids_lt {q : ℕ} (hq : q ∈ kids Q x) : q < L := by
  rw [mem_kids] at hq
  by_contra hn
  have h1 : x ≤ q := hmin q hq.1 (not_lt.mp hn)
  have h2 : q ≤ x + 1 := Nat.le_of_dvd (Nat.succ_pos x) hq.2
  obtain ⟨a, ha⟩ := h.odd hx
  obtain ⟨b, hb⟩ := h.odd hq.1
  have hqx : q = x := by omega
  have hdx : x ∣ x + 1 := hqx ▸ hq.2
  have h3 : x ∣ 1 := (Nat.dvd_add_right (dvd_refl x)).mp hdx
  have h4 := (h.prime x hx).two_le
  have h5 := Nat.le_of_dvd one_pos h3
  omega

lemma kids_sub_roots : kids Q x ⊆ roots Q L := by
  intro q hq
  have hlt := kids_lt h hx hLx hmin hq
  rw [mem_kids] at hq
  rw [mem_roots]
  refine ⟨⟨hq.1, hlt⟩, fun p hp hpL hd => ?_⟩
  have he := h.parent_unique hq.1 hp hx hd hq.2
  omega

lemma remaining_budget : (x + 1).factorization 3 ≤
    3 - ∑ p ∈ below Q L, (p + 1).factorization 3 := by
  have hnot : x ∉ below Q L := by
    rw [mem_below]
    omega
  have hsub : insert x (below Q L) ⊆ Q := by
    intro p hp
    rcases mem_insert.mp hp with rfl | hp
    · exact hx
    · exact (mem_below.mp hp).1
  have hb := le_trans (Finset.sum_le_sum_of_subset hsub
      (f := fun p => (p + 1).factorization 3)) h.budget
  rw [Finset.sum_insert hnot] at hb
  omega

lemma candidate : ∃ b j S, 0 < b ∧
    j ≤ 3 - ∑ p ∈ below Q L, (p + 1).factorization 3 ∧
    S ⊆ roots Q L ∧ x + 1 = 2 ^ b * (3 ^ j * ∏ q ∈ S, q) := by
  obtain ⟨b, hb, he⟩ := h.succ_eq_pos hx
  exact ⟨b, (x + 1).factorization 3, kids Q x, hb,
    remaining_budget h hx hLx hmin, kids_sub_roots h hx hLx hmin, he⟩

omit h in
lemma below_succ : below Q (x + 1) = insert x (below Q L) := by
  ext y
  simp only [mem_below, mem_insert]
  constructor
  · rintro ⟨hy, hyx⟩
    by_cases hyL : y < L
    · exact Or.inr ⟨hy, hyL⟩
    · left
      have h1 := hmin y hy (not_lt.mp hyL)
      omega
  · rintro (hyx | ⟨hy, hyL⟩)
    · rw [hyx]; exact ⟨hx, Nat.lt_succ_self _⟩
    · exact ⟨hy, by omega⟩

lemma roots_succ : roots Q (x + 1) = insert x (roots Q L \ kids Q x) := by
  have hnp : ∀ p ∈ Q, p < x + 1 → ¬ x ∣ p + 1 := by
    intro p hp hpx hd
    have h1 : x ≤ p + 1 := Nat.le_of_dvd (Nat.succ_pos p) hd
    obtain ⟨a, ha⟩ := h.odd hx
    obtain ⟨b, hb⟩ := h.odd hp
    have hpx' : p = x := by omega
    rw [hpx'] at hd
    have h3 : x ∣ 1 := (Nat.dvd_add_right (dvd_refl x)).mp hd
    have h4 := (h.prime x hx).two_le
    have h5 := Nat.le_of_dvd one_pos h3
    omega
  ext r
  simp only [mem_roots, mem_insert, mem_sdiff, mem_kids]
  constructor
  · rintro ⟨⟨hr, hrx⟩, hroot⟩
    by_cases hrL : r < L
    · right
      refine ⟨⟨⟨hr, hrL⟩, fun p hp hpL => hroot p hp (by omega)⟩, ?_⟩
      rintro ⟨_, hd⟩
      exact hroot x hx (Nat.lt_succ_self x) hd
    · left
      have h1 := hmin r hr (not_lt.mp hrL)
      omega
  · rintro (rfl | ⟨⟨⟨hr, hrL⟩, hroot⟩, hnk⟩)
    · exact ⟨⟨hx, Nat.lt_succ_self _⟩, hnp⟩
    · refine ⟨⟨hr, by omega⟩, fun p hp hpx hd => ?_⟩
      by_cases hpL : p < L
      · exact hroot p hp hpL hd
      · have h1 := hmin p hp (not_lt.mp hpL)
        have he : p = x := by omega
        rw [he] at hd
        exact hnk ⟨hr, hd⟩

end step

def potential (f : ℕ → ℕ) (Q : Finset ℕ) (L : ℕ) : ℕ :=
  (3 - ∑ p ∈ below Q L, (p + 1).factorization 3) + ∑ r ∈ roots Q L, f r

end Seed17Forest

namespace Seed17Search

lemma prod_eq (l : List ℕ) : prod l = l.prod := by
  exact List.prod_eq_foldl.symm

lemma prod_pos (l : List ℕ) (hl : ∀ r ∈ l, 0 < r) : 0 < l.prod := by
  induction l with
  | nil => simp
  | cons r rs ih =>
    rw [List.prod_cons]
    exact Nat.mul_pos (hl r (by simp)) (ih (fun x hx => hl x (by simp [hx])))

lemma subsets_filtered (bound : ℕ) (p : ℕ → Bool) :
    ∀ (l : List ℕ) (D : ℕ) (S : List ℕ),
      (∀ r ∈ l, 0 < r) →
      2 * D * (l.filter p).prod ≤ bound + 1 →
      (D * (l.filter p).prod, (l.filter p).reverse ++ S) ∈ subsets bound l D S := by
  intro l
  induction l with
  | nil => intro D S hl hb; simp [subsets]
  | cons r rs ih =>
    intro D S hl hb
    simp only [subsets, force_eq]
    have hrs : ∀ x ∈ rs, 0 < x := fun x hx => hl x (by simp [hx])
    have hprod : 0 < (rs.filter p).prod := prod_pos _ (fun x hx => hrs x (List.mem_filter.mp hx).1)
    cases hp : p r with
    | false =>
      simp only [List.filter_cons, hp, Bool.false_eq_true, ↓reduceIte] at hb ⊢
      apply List.mem_append_left
      exact ih D S hrs hb
    | true =>
      simp only [List.filter_cons, hp, ↓reduceIte, List.prod_cons] at hb
      have hb' : 2 * D * r ≤ bound + 1 := by nlinarith
      have hi := ih (D*r) (r::S) hrs (by simpa only [Nat.mul_assoc] using hb)
      apply List.mem_append_right
      rw [if_pos hb']
      simpa only [List.filter_cons, hp, ↓reduceIte, List.prod_cons,
        List.reverse_cons, List.append_assoc, List.singleton_append, Nat.mul_assoc] using hi

lemma log2_mono {m n : Nat} (h : m ≤ n) : m.log2 ≤ n.log2 := by
  simpa only [Nat.log2_eq_log_two] using (Nat.log_mono_right (b := 2) h)

lemma candidates_complete {rts S : List ℕ} {c L X q j b D : ℕ}
    (hS : (D, S) ∈ subsets X rts 1 []) (hD : 0 < D)
    (hj : j ≤ c) (hb : 0 < b) (he : q + 1 = 2^b * (3^j * D))
    (hL : L ≤ q) (hX : q ≤ X)
    (hban : q ∉ [2,3,17,23,137,547])
    (hpass : primePass q = true) :
    (q,j,S) ∈ candidates rts c L X := by
  have hm : 0 < 3^j * D := Nat.mul_pos (by positivity) hD
  have hpow : 2^b ≤ (X+1)/(3^j*D) := by
    apply (Nat.le_div_iff_mul_le hm).mpr
    omega
  have hhi : b ≤ Nat.log2 ((X+1)/(3^j*D)) := by
    have hp : 0 < 2^b := by positivity
    exact (Nat.le_log2 (by omega)).mpr hpow
  have hquot : (L+1)/(3^j*D) ≤ 2^b := by
    apply Nat.div_le_of_le_mul
    rw [Nat.mul_comm (3^j*D), ← he]
    omega
  have hlo : Nat.log2 ((L+1)/(3^j*D)) ≤ b := by
    simpa only [Nat.log2_two_pow] using log2_mono hquot
  rw [candidates, List.mem_flatMap]
  refine ⟨(D,S), hS, ?_⟩
  rw [List.mem_flatMap]
  refine ⟨j, List.mem_range.mpr (by omega), ?_⟩
  simp only [force_eq, S17FastLog.fastLog_eq]
  rw [List.mem_filterMap]
  refine ⟨b - Nat.log2 ((L+1)/(3^j*D)), ?_, ?_⟩
  · apply List.mem_range.mpr
    omega
  have hbi : Nat.log2 ((L+1)/(3^j*D)) + (b - Nat.log2 ((L+1)/(3^j*D))) = b := by omega
  have hq : 2^b*(3^j*D)-1 = q := by omega
  have hcontains : [2,3,17,23,137,547].contains q = false := by
    simpa using hban
  simp only [hbi, hq, hb, hL, hX, decide_true, hpass,
    hcontains, Bool.not_false, Bool.and_true, if_true]

end Seed17Search

namespace Seed17Forest

open Finset

def rho (Q : Finset ℕ) : ℚ := ∏ q ∈ Q, (1 + 1 / (q : ℚ))

def hh (a : ℚ) : ℚ := (a + 1) / (a - 1)

def aa (L r : ℕ) : ℕ := max L (2 * r - 1)

def g (L r : ℕ) : ℚ := hh (aa L r)

def PP (L : ℕ) : ℕ := 2 ^ (Nat.log2 L + 1)

def mf (P : ℚ) : ℚ := P / (P - 4)

def mm (L : ℕ) : ℚ := mf (PP L)

lemma hh_anti {a b : ℚ} (ha : 1 < a) (hab : a ≤ b) : hh b ≤ hh a := by
  unfold hh
  apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
  nlinarith

lemma one_le_hh {a : ℚ} (ha : 1 < a) : 1 ≤ hh a := by
  unfold hh
  apply (le_div_iff₀ (by linarith)).mpr
  linarith

lemma hh_step {x : ℚ} (hx : 1 < x) : (1 + 1 / x) * hh (2 * x - 1) = hh x := by
  have hx0 : x ≠ 0 := by linarith
  have hx1 : x - 1 ≠ 0 := by linarith
  have hx2 : 2 * x - 1 - 1 ≠ 0 := by linarith
  have he : hh (2 * x - 1) = x / (x - 1) := by
    unfold hh
    apply (div_eq_div_iff hx2 hx1).mpr
    ring
  rw [he]
  unfold hh
  rw [← mul_div_assoc, add_mul, one_mul, one_div, inv_mul_cancel₀ hx0]

lemma mf_anti {a b : ℚ} (ha : 4 < a) (hab : a ≤ b) : mf b ≤ mf a := by
  unfold mf
  apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
  nlinarith

lemma one_le_mf {a : ℚ} (ha : 4 < a) : 1 ≤ mf a := by
  unfold mf
  apply (le_div_iff₀ (by linarith)).mpr
  linarith

lemma mers_ineq {y : ℚ} (hy : 4 < y) : y / (y - 2) * mf (2 * y) ≤ mf y := by
  unfold mf
  rw [div_mul_div_comm]
  apply (div_le_div_iff₀ (mul_pos (by linarith) (by linarith)) (by linarith)).mpr
  nlinarith

lemma aa_cast_gt {L : ℕ} (hL : 4 ≤ L) (r : ℕ) : (1 : ℚ) < (aa L r : ℚ) := by
  have hn : 4 ≤ aa L r := hL.trans (le_max_left _ _)
  have hq : (4 : ℚ) ≤ (aa L r : ℚ) := by exact_mod_cast hn
  linarith

lemma one_le_g {L : ℕ} (hL : 4 ≤ L) (r : ℕ) : 1 ≤ g L r :=
  one_le_hh (aa_cast_gt hL r)

lemma g_anti {L M : ℕ} (hL : 4 ≤ L) (hLM : L ≤ M) (r : ℕ) : g M r ≤ g L r := by
  apply hh_anti (aa_cast_gt hL r)
  exact_mod_cast (max_le_max hLM (le_refl (2 * r - 1)))

lemma g_step_eq {x : ℕ} (hx : 2 ≤ x) :
    (1 + 1 / (x : ℚ)) * g (x + 1) x = hh x := by
  have hm : aa (x + 1) x = 2 * x - 1 := max_eq_right (by omega)
  have hcast : ((2 * x - 1 : ℕ) : ℚ) = 2 * (x : ℚ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ 2 * x)]
    norm_num
  have hqx : (2 : ℚ) ≤ (x : ℚ) := by exact_mod_cast hx
  unfold g
  rw [hm, hcast]
  exact hh_step (by linarith)

lemma g_step {L x r : ℕ} (hL : 4 ≤ L) (hLx : L ≤ x) (hr : 2 * r - 1 ≤ x) :
    (1 + 1 / (x : ℚ)) * g (x + 1) x ≤ g L r := by
  rw [g_step_eq (by omega : 2 ≤ x)]
  apply hh_anti (aa_cast_gt hL r)
  exact_mod_cast (max_le hLx hr)

lemma PP_gt (L : ℕ) : L < PP L := Nat.lt_log2_self

lemma PP_cast_gt {L : ℕ} (hL : 4 ≤ L) : (4 : ℚ) < (PP L : ℚ) := by
  exact_mod_cast (lt_of_le_of_lt hL (PP_gt L))

lemma PP_mono {L M : ℕ} (hL : L ≠ 0) (hLM : L ≤ M) : PP L ≤ PP M := by
  unfold PP
  apply Nat.pow_le_pow_right (by decide : 0 < 2)
  have hl := Nat.log2_self_le hL
  have hm : M < 2 ^ (M.log2 + 1) := Nat.lt_log2_self
  have he : 2 ^ L.log2 < 2 ^ (M.log2 + 1) := lt_of_le_of_lt (hl.trans hLM) hm
  have hb := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp he
  omega

lemma one_le_mm {L : ℕ} (hL : 4 ≤ L) : 1 ≤ mm L := one_le_mf (PP_cast_gt hL)

lemma mm_anti {L M : ℕ} (hL : 4 ≤ L) (hLM : L ≤ M) : mm M ≤ mm L := by
  apply mf_anti (PP_cast_gt hL)
  exact_mod_cast (PP_mono (by omega : L ≠ 0) hLM)

lemma mm_step {L x b : ℕ} (hL : 4 ≤ L) (hLx : L ≤ x) (he : x + 1 = 2 ^ b) :
    hh x * mm (x + 1) ≤ mm L := by
  have hnext : PP (x + 1) = 2 * 2 ^ b := by
    simp only [PP, he, Nat.log2_two_pow, pow_succ]
    omega
  have hlim : PP L ≤ 2 ^ b := by
    unfold PP
    apply Nat.pow_le_pow_right (by decide : 0 < 2)
    have hl := Nat.log2_self_le (by omega : L ≠ 0)
    have he' : 2 ^ L.log2 < 2 ^ b := by omega
    have hb := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp he'
    omega
  have hp : ((2 ^ b : ℕ) : ℚ) = (x : ℚ) + 1 := by exact_mod_cast he.symm
  have hx : (4 : ℚ) ≤ (x : ℚ) := by exact_mod_cast hL.trans hLx
  have hp4 : (4 : ℚ) < ((2 ^ b : ℕ) : ℚ) := by linarith
  have hhx : hh x = ((2 ^ b : ℕ) : ℚ) / (((2 ^ b : ℕ) : ℚ) - 2) := by
    rw [hp]
    unfold hh
    congr 1
    ring
  have hmx : mm (x + 1) = mf (2 * ((2 ^ b : ℕ) : ℚ)) := by
    unfold mm
    rw [hnext]
    norm_num
  rw [hhx, hmx]
  apply (mers_ineq hp4).trans
  apply mf_anti (PP_cast_gt hL)
  exact_mod_cast hlim

lemma one_le_prod {ι : Type*} (S : Finset ι) (f : ι → ℚ)
    (hf : ∀ i ∈ S, 1 ≤ f i) : 1 ≤ ∏ i ∈ S, f i := by
  simpa only [Finset.prod_const_one] using
    (Finset.prod_le_prod (fun i hi => (show (0 : ℚ) ≤ 1 by decide)) hf)

lemma rho_nonneg (Q : Finset ℕ) : 0 ≤ rho Q :=
  Finset.prod_nonneg (fun p hp => by positivity)

lemma rho_mono {S T : Finset ℕ} (h : S ⊆ T) : rho S ≤ rho T := by
  have hS := rho_nonneg S
  have hT : 1 ≤ ∏ q ∈ T \ S, (1 + 1 / (q : ℚ)) :=
    one_le_prod _ _ (fun q hq => by
      have : (0 : ℚ) ≤ 1 / (q : ℚ) := by positivity
      linarith)
  have he : (∏ q ∈ T \ S, (1 + 1 / (q : ℚ))) * rho S = rho T := Finset.prod_sdiff h
  nlinarith

lemma hhL_ge {L x : ℕ} (hL : 4 ≤ L) (hLx : L ≤ x) : hh (x : ℚ) ≤ hh (L : ℚ) := by
  have hL' : (4 : ℚ) ≤ (L : ℚ) := by exact_mod_cast hL
  apply hh_anti (by linarith)
  exact_mod_cast hLx

lemma one_le_hhL {L : ℕ} (hL : 4 ≤ L) : 1 ≤ hh (L : ℚ) := by
  have hL' : (4 : ℚ) ≤ (L : ℚ) := by exact_mod_cast hL
  exact one_le_hh (by linarith)

lemma tail_key {Q : Finset ℕ} (h : Config Q) {L x c : ℕ}
    (hL : 4 ≤ L) (hx : x ∈ Q) (hLx : L ≤ x)
    (hmin : ∀ y ∈ Q, L ≤ y → x ≤ y)
    (hjc : (x + 1).factorization 3 ≤ c) :
    (1 + 1 / (x : ℚ)) * g (x + 1) x * mm (x + 1) *
      hh ((x + 1 : ℕ) : ℚ) ^ (c - (x + 1).factorization 3) ≤
      (∏ r ∈ kids Q x, g L r) * mm L * hh (L : ℚ) ^ c := by
  set j := (x + 1).factorization 3
  have hx4 : 4 ≤ x := hL.trans hLx
  have hx14 : 4 ≤ x + 1 := by omega
  have hH := one_le_hhL hL
  have hH0 := le_trans zero_le_one hH
  have hH1 := one_le_hhL hx14
  have hH10 := le_trans zero_le_one hH1
  have hmL := le_trans zero_le_one (one_le_mm hL)
  have hm1 := le_trans zero_le_one (one_le_mm hx14)
  have hmle := mm_anti hL (by omega : L ≤ x + 1)
  have hhule := hhL_ge hL (by omega : L ≤ x + 1)
  have hpow (t : ℕ) : hh ((x + 1 : ℕ) : ℚ) ^ t ≤ hh (L : ℚ) ^ t :=
    pow_le_pow_left₀ hH10 hhule t
  have hrootprod : 1 ≤ ∏ r ∈ kids Q x, g L r :=
    one_le_prod _ _ (fun r hr => one_le_g hL r)
  have hrootprod0 := le_trans zero_le_one hrootprod
  rw [g_step_eq (by omega : 2 ≤ x)]
  obtain ⟨b, hb⟩ := h.succ_eq hx
  by_cases hj : j = 0
  · rw [hj, Nat.sub_zero]
    by_cases hempty : kids Q x = ∅
    · rw [hempty, Finset.prod_empty, one_mul]
      have hj' : (x + 1).factorization 3 = 0 := hj
      rw [hempty, Finset.prod_empty, mul_one, hj', pow_zero, mul_one] at hb
      calc hh (x : ℚ) * mm (x + 1) * hh ((x + 1 : ℕ) : ℚ) ^ c
          ≤ mm L * hh ((x + 1 : ℕ) : ℚ) ^ c :=
            mul_le_mul_of_nonneg_right (mm_step hL hLx hb) (pow_nonneg hH10 _)
        _ ≤ mm L * hh (L : ℚ) ^ c := mul_le_mul_of_nonneg_left (hpow c) hmL
    · obtain ⟨r, hr⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
      have hrQ := (mem_kids.mp hr).1
      have hrd := (mem_kids.mp hr).2
      have hrx : 2 * r - 1 ≤ x := by
        obtain ⟨t, ht⟩ := hrd
        obtain ⟨a, ha⟩ := h.odd hx
        obtain ⟨b, hb⟩ := h.odd hrQ
        have ht2 : 2 ≤ t := by
          by_contra hn
          have ht' : t = 0 ∨ t = 1 := by omega
          rcases ht' with rfl | rfl <;> omega
        have hmul := Nat.mul_le_mul_left r ht2
        omega
      have hgstep := g_step hL hLx hrx
      rw [g_step_eq (by omega : 2 ≤ x)] at hgstep
      have hgprod : g L r ≤ ∏ r ∈ kids Q x, g L r := by
        rw [← Finset.mul_prod_erase _ _ hr]
        have hrest := one_le_prod ((kids Q x).erase r) (g L)
          (fun s hs => one_le_g hL s)
        exact le_mul_of_one_le_right (le_trans zero_le_one (one_le_g hL r)) hrest
      have hhprod := hgstep.trans hgprod
      apply mul_le_mul
      · exact mul_le_mul hhprod hmle hm1 hrootprod0
      · exact hpow c
      · exact pow_nonneg hH10 _
      · exact mul_nonneg hrootprod0 hmL
  · have hj1 : 1 ≤ j := by omega
    have hhx := hhL_ge hL hLx
    have hpowexp : hh (L : ℚ) ^ (c - j) ≤ hh (L : ℚ) ^ (c - 1) :=
      pow_le_pow_right₀ hH (by omega)
    have he : hh (L : ℚ) * hh (L : ℚ) ^ (c - 1) = hh (L : ℚ) ^ c := by
      rw [← pow_succ']
      congr 1
      omega
    calc hh (x : ℚ) * mm (x + 1) * hh ((x + 1 : ℕ) : ℚ) ^ (c - j)
        ≤ hh (L : ℚ) * mm L * hh (L : ℚ) ^ (c - 1) :=
          mul_le_mul (mul_le_mul hhx hmle hm1 hH0) ((hpow _).trans hpowexp)
            (pow_nonneg hH10 _) (mul_nonneg hH0 hmL)
      _ = mm L * hh (L : ℚ) ^ c := by rw [← he]; ring
      _ ≤ (∏ r ∈ kids Q x, g L r) * mm L * hh (L : ℚ) ^ c := by
        exact mul_le_mul_of_nonneg_right
          (le_mul_of_one_le_left hmL hrootprod) (pow_nonneg hH0 _)

lemma tail_bound {Q : Finset ℕ} (h : Config Q) :
    ∀ k L c : ℕ, 4 ≤ L → (Q.filter (L ≤ ·)).card ≤ k →
      (∑ p ∈ Q.filter (L ≤ ·), (p + 1).factorization 3) ≤ c →
      rho Q ≤ rho (below Q L) * (∏ r ∈ roots Q L, g L r) * mm L * hh (L : ℚ) ^ c := by
  intro k
  induction k with
  | zero =>
    intro L c hL hcard hcap
    have hempty : Q.filter (L ≤ ·) = ∅ := Finset.card_eq_zero.mp (by omega)
    have he : below Q L = Q := by
      ext p
      rw [mem_below]
      refine ⟨And.left, fun hp => ⟨hp, ?_⟩⟩
      by_contra hn
      have hmem : p ∈ Q.filter (L ≤ ·) := mem_filter.mpr ⟨hp, by omega⟩
      rw [hempty] at hmem
      exact notMem_empty p hmem
    rw [he]
    have hP := one_le_prod (roots Q L) (g L) (fun r hr => one_le_g hL r)
    have hM := one_le_mm hL
    have hH : 1 ≤ hh (L : ℚ) ^ c := one_le_pow₀ (one_le_hhL hL)
    have hrho := rho_nonneg Q
    have hPM : 1 ≤ (∏ r ∈ roots Q L, g L r) * mm L := by
      simpa using mul_le_mul hP hM zero_le_one (le_trans zero_le_one hP)
    have hPMH : 1 ≤ (∏ r ∈ roots Q L, g L r) * mm L * hh (L : ℚ) ^ c := by
      simpa using mul_le_mul hPM hH zero_le_one (le_trans zero_le_one hPM)
    have hh := mul_le_mul_of_nonneg_left hPMH hrho
    simpa only [mul_one, mul_assoc] using hh
  | succ k ih =>
    intro L c hL hcard hcap
    by_cases hempty : Q.filter (L ≤ ·) = ∅
    · exact ih L c hL (by rw [hempty]; simp) hcap
    · have hne : (Q.filter (L ≤ ·)).Nonempty := nonempty_iff_ne_empty.mpr hempty
      let x := (Q.filter (L ≤ ·)).min' hne
      have hxF : x ∈ Q.filter (L ≤ ·) := min'_mem _ hne
      have hx := (mem_filter.mp hxF).1
      have hLx := (mem_filter.mp hxF).2
      have hmin : ∀ y ∈ Q, L ≤ y → x ≤ y := by
        intro y hy hLy
        exact min'_le _ _ (mem_filter.mpr ⟨hy, hLy⟩)
      have hsplit : Q.filter (L ≤ ·) = insert x (Q.filter (x + 1 ≤ ·)) := by
        ext y
        simp only [mem_filter, mem_insert]
        constructor
        · rintro ⟨hy, hLy⟩
          have hxy := hmin y hy hLy
          by_cases he : y = x
          · exact Or.inl he
          · exact Or.inr ⟨hy, by omega⟩
        · rintro (rfl | ⟨hy, hxy⟩)
          · exact ⟨hx, hLx⟩
          · exact ⟨hy, by omega⟩
      have hxn : x ∉ Q.filter (x + 1 ≤ ·) := by simp
      rw [hsplit, sum_insert hxn] at hcap
      rw [hsplit, card_insert_of_notMem hxn] at hcard
      set j := (x + 1).factorization 3
      have hi := ih (x + 1) (c - j) (by omega) (by omega) (by omega)
      have hxnb : x ∉ below Q L := by
        intro hm
        have hlt := (mem_below.mp hm).2
        omega
      have hxnr : x ∉ roots Q L \ kids Q x := by
        intro hm
        have hlt := (mem_roots.mp (mem_sdiff.mp hm).1).1.2
        omega
      have hks := kids_sub_roots h hx hLx hmin
      have hrho : rho (insert x (below Q L)) = (1 + 1 / (x : ℚ)) * rho (below Q L) := by
        exact prod_insert hxnb
      rw [below_succ hx hLx hmin, hrho, roots_succ h hx hLx hmin, prod_insert hxnr] at hi
      have hC : (∏ r ∈ roots Q L \ kids Q x, g (x + 1) r) ≤
          ∏ r ∈ roots Q L \ kids Q x, g L r :=
        prod_le_prod (fun r hr => le_trans zero_le_one (one_le_g (by omega) r))
          (fun r hr => g_anti hL (by omega) r)
      have hA := rho_nonneg (below Q L)
      have hC0 : 0 ≤ ∏ r ∈ roots Q L \ kids Q x, g L r :=
        prod_nonneg (fun r hr => le_trans zero_le_one (one_le_g hL r))
      have hK0 : 0 ≤ (1 + 1 / (x : ℚ)) * g (x + 1) x * mm (x + 1) *
          hh ((x + 1 : ℕ) : ℚ) ^ (c - j) := by
        apply mul_nonneg
        · apply mul_nonneg
          · exact mul_nonneg (by positivity) (le_trans zero_le_one (one_le_g (by omega) x))
          · exact le_trans zero_le_one (one_le_mm (by omega))
        · exact pow_nonneg (le_trans zero_le_one (one_le_hhL (by omega))) _
      have hkey := tail_key h hL hx hLx hmin (by omega : (x + 1).factorization 3 ≤ c)
      have hprod : (∏ r ∈ roots Q L \ kids Q x, g L r) * (∏ r ∈ kids Q x, g L r) =
          ∏ r ∈ roots Q L, g L r := prod_sdiff hks
      calc rho Q ≤ (1 + 1 / (x : ℚ)) * rho (below Q L) *
            (g (x + 1) x * ∏ r ∈ roots Q L \ kids Q x, g (x + 1) r) *
            mm (x + 1) * hh ((x + 1 : ℕ) : ℚ) ^ (c - j) := hi
        _ = rho (below Q L) * (∏ r ∈ roots Q L \ kids Q x, g (x + 1) r) *
            ((1 + 1 / (x : ℚ)) * g (x + 1) x * mm (x + 1) *
              hh ((x + 1 : ℕ) : ℚ) ^ (c - j)) := by ring
        _ ≤ rho (below Q L) * (∏ r ∈ roots Q L \ kids Q x, g L r) *
            ((∏ r ∈ kids Q x, g L r) * mm L * hh (L : ℚ) ^ c) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hC hA) hkey hK0 (mul_nonneg hA hC0)
        _ = rho (below Q L) * (∏ r ∈ roots Q L, g L r) * mm L * hh (L : ℚ) ^ c := by
          rw [← hprod]
          ring

end Seed17Forest

namespace Seed17Search

open Finset Seed17Forest

structure Inv (Q : Finset ℕ) (required L : ℕ) (rts : List ℕ)
    (c n d : ℕ) (seen : Bool) : Prop where
  nodup : rts.Nodup
  mem : ∀ r, r ∈ rts ↔ r ∈ roots Q L
  hn : n = ∏ p ∈ below Q L, (p+1)
  hd : d = ∏ p ∈ below Q L, p
  hc : (∑ p ∈ below Q L, (p+1).factorization 3) + c = 3
  hs : seen = true ↔ required = 0 ∨ required ∈ below Q L
  hL : 4 ≤ L

lemma Inv.rho_eq {Q : Finset ℕ} (h : Config Q) {required L c n d : ℕ}
    {rts : List ℕ} {seen : Bool} (i : Inv Q required L rts c n d seen) :
    rho (below Q L) = (n : ℚ)/d ∧ 0 < d := by
  have hp : ∀ p ∈ below Q L, 0 < p :=
    fun p hp => (h.prime p (mem_below.mp hp).1).pos
  refine ⟨?_, ?_⟩
  · rw [i.hn, i.hd]
    push_cast
    unfold rho
    rw [← Finset.prod_div_distrib]
    apply Finset.prod_congr rfl
    intro p hp'
    have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast (hp p hp').ne'
    field_simp
  · rw [i.hd]
    exact Finset.prod_pos hp

lemma Inv.tail_budget {Q : Finset ℕ} (h : Config Q) {required L c n d : ℕ}
    {rts : List ℕ} {seen : Bool} (i : Inv Q required L rts c n d seen) :
    ∑ p ∈ Q.filter (L ≤ ·), (p+1).factorization 3 ≤ c := by
  have hs := Finset.sum_filter_add_sum_filter_not Q (fun p => p < L)
    (fun p => (p+1).factorization 3)
  simp only [not_lt] at hs
  have hi := i.hc
  have hb := h.budget
  unfold below at hi
  omega

lemma Inv.advance {Q : Finset ℕ} {required L L' c n d : ℕ}
    {rts : List ℕ} {seen : Bool} (i : Inv Q required L rts c n d seen)
    (hLL : L ≤ L') (hno : ∀ y ∈ Q, L ≤ y → L' ≤ y) :
    Inv Q required L' rts c n d seen := by
  have hb : below Q L' = below Q L := by
    ext y
    simp only [mem_below]
    constructor
    · rintro ⟨hy, hyL⟩
      exact ⟨hy, by by_contra hn; have := hno y hy (by omega); omega⟩
    · rintro ⟨hy, hyL⟩
      exact ⟨hy, by omega⟩
  have hr : roots Q L' = roots Q L := by unfold roots; rw [hb]
  exact ⟨i.nodup, by rw [hr]; exact i.mem, by rw [hb]; exact i.hn,
    by rw [hb]; exact i.hd, by rw [hb]; exact i.hc,
    by rw [hb]; exact i.hs, i.hL.trans hLL⟩

lemma Inv.step {Q : Finset ℕ} (h : Config Q) {required L c n d x j : ℕ}
    {rts S : List ℕ} {seen : Bool} (i : Inv Q required L rts c n d seen)
    (hx : x ∈ Q) (hLx : L ≤ x) (hmin : ∀ y ∈ Q, L ≤ y → x ≤ y)
    (hS : ∀ r, r ∈ S ↔ r ∈ kids Q x) (hj : j = (x+1).factorization 3) :
    Inv Q required (x+1) (x :: rts.filter (fun r => !S.contains r))
      (c-j) (n*(x+1)) (d*x) (seen || x == required) := by
  have hb := below_succ hx hLx hmin
  have hr := roots_succ h hx hLx hmin
  have hxn : x ∉ below Q L := by rw [mem_below]; omega
  have hxr : x ∉ rts := by
    intro hh
    have hh' := (mem_roots.mp ((i.mem x).mp hh)).1.2
    omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, by have := i.hL; omega⟩
  · exact List.nodup_cons.mpr ⟨fun hh => hxr (List.mem_filter.mp hh).1, i.nodup.filter _⟩
  · intro r
    rw [hr]
    simp only [List.mem_cons, List.mem_filter, Bool.not_eq_true',
      List.contains_eq_mem, decide_eq_false_iff_not, i.mem, hS, Finset.mem_insert, Finset.mem_sdiff]
  · rw [hb, Finset.prod_insert hxn, i.hn]
    exact Nat.mul_comm _ _
  · rw [hb, Finset.prod_insert hxn, i.hd]
    exact Nat.mul_comm _ _
  · rw [hb, Finset.sum_insert hxn, ← hj]
    have hcap := remaining_budget h hx hLx hmin
    have hi := i.hc
    omega
  · rw [hb]
    simp only [Bool.or_eq_true, beq_iff_eq, i.hs, Finset.mem_insert]
    tauto

lemma Inv.potential_eq {Q : Finset ℕ} {required L c n d : ℕ}
    {rts : List ℕ} {seen : Bool} (i : Inv Q required L rts c n d seen) :
    potential c rts = Seed17Forest.potential charge Q L := by
  have hr : rts.toFinset = roots Q L := by
    ext r
    simpa only [List.mem_toFinset] using i.mem r
  have hc : c = 3 - ∑ p ∈ below Q L, (p+1).factorization 3 := by
    have := i.hc
    omega
  unfold potential Seed17Forest.potential
  rw [hc, ← List.sum_toFinset _ i.nodup, hr]

end Seed17Search

namespace Seed17Search

open Finset Seed17Forest

lemma next_candidate {Q : Finset ℕ} (h : Config Q) {required L c n d x X : ℕ}
    {rts : List ℕ} {seen : Bool} (i : Inv Q required L rts c n d seen)
    (hx : x ∈ Q) (hLx : L ≤ x) (hmin : ∀ y ∈ Q, L ≤ y → x ≤ y)
    (hX : x ≤ X) (hban : x ∉ [2, 3, 17, 23, 137, 547]) (hpass : primePass x = true) :
    ∃ S : List ℕ, (x, (x + 1).factorization 3, S) ∈ candidates rts c L X ∧
      (∀ r, r ∈ S ↔ r ∈ kids Q x) := by
  let pred : ℕ → Bool := fun r => decide (r ∈ kids Q x)
  let t := rts.filter pred
  have hmem : ∀ r, r ∈ t ↔ r ∈ kids Q x := by
    intro r
    change r ∈ rts.filter pred ↔ _
    simp only [List.mem_filter, pred, decide_eq_true_eq]
    refine ⟨And.right, fun hr => ⟨?_, hr⟩⟩
    exact (i.mem r).mpr (kids_sub_roots h hx hLx hmin hr)
  have hfin : t.toFinset = kids Q x := by
    ext r
    simpa only [List.mem_toFinset] using hmem r
  have hnodup : t.Nodup := i.nodup.filter pred
  have hprod : t.prod = ∏ r ∈ kids Q x, r := by
    rw [← hfin]
    symm
    simpa only [List.map_id'] using (List.prod_toFinset (fun r : ℕ => r) hnodup)
  have hrts : ∀ r ∈ rts, 0 < r := by
    intro r hr
    exact (h.prime r (mem_roots.mp ((i.mem r).mp hr)).1.1).pos
  have hprodpos : 0 < t.prod := prod_pos _ (fun r hr => hrts r (List.mem_filter.mp hr).1)
  obtain ⟨b, hb, he⟩ := h.succ_eq_pos hx
  rw [← hprod] at he
  have hj : (x + 1).factorization 3 ≤ c := by
    have hc := remaining_budget h hx hLx hmin
    have hi := i.hc
    omega
  have htwo : 2 ≤ 2 ^ b := by
    have hp := Nat.pow_le_pow_right (by decide : 0 < 2) hb
    simpa only [pow_one] using hp
  have hdp : t.prod ≤ 3 ^ (x + 1).factorization 3 * t.prod :=
    Nat.le_mul_of_pos_left _ (by positivity)
  have hbnd : 2 * 1 * t.prod ≤ X + 1 := by
    have hp := Nat.mul_le_mul htwo hdp
    rw [← he] at hp
    omega
  have hsub : (t.prod, t.reverse) ∈ subsets X rts 1 [] := by
    simpa only [one_mul, List.append_nil] using
      (subsets_filtered X pred rts 1 [] hrts hbnd)
  refine ⟨t.reverse, candidates_complete hsub hprodpos hj hb he hLx hX hban hpass, ?_⟩
  intro r
  simpa only [List.mem_reverse] using hmem r

end Seed17Search

namespace Seed17Search

open Seed17Forest

lemma prod_eq_listProd (l : List ℕ) : prod l = l.prod := by
  exact List.prod_eq_foldl.symm

lemma denominator_pos {L : ℕ} (hL : 4 ≤ L) (rts : List ℕ) :
    0 < denominator rts L := by
  induction rts with
  | nil => simp [denominator, prod_eq_listProd]
  | cons r rs ih =>
    have ha : 0 < max L (2*r-1) - 1 := by
      have := le_max_left L (2*r-1)
      omega
    simpa only [denominator, prod_eq_listProd, List.map_cons, List.prod_cons] using
      Nat.mul_pos ha ih

lemma g_as_ratio {L : ℕ} (hL : 4 ≤ L) (r : ℕ) :
    g L r = ((max L (2*r-1) + 1 : ℕ) : ℚ) /
      ((max L (2*r-1) - 1 : ℕ) : ℚ) := by
  have ha : 1 ≤ max L (2*r-1) := by
    have := le_max_left L (2*r-1)
    omega
  simp only [g, hh, aa, Nat.cast_add, Nat.cast_one, Nat.cast_sub ha]

lemma list_g_ratio {L : ℕ} (hL : 4 ≤ L) (rts : List ℕ) :
    (rts.map (g L)).prod = (numerator rts L : ℚ) / (denominator rts L : ℚ) := by
  induction rts with
  | nil => simp [numerator, denominator, prod_eq_listProd]
  | cons r rs ih =>
    simp only [List.map_cons, List.prod_cons, g_as_ratio hL, ih]
    simp only [numerator, denominator, prod_eq_listProd, List.map_cons,
      List.prod_cons, Nat.cast_mul]
    exact div_mul_div_comm _ _ _ _

lemma tailOK_sound {rts : List ℕ} {c n d L : ℕ}
    (hL : 4 ≤ L) (hd : 0 < d) (hok : tailOK rts c n d L = true) :
    (n : ℚ) / d * (rts.map (g L)).prod * mm L * hh (L : ℚ)^c ≤
      (459 : ℚ) / 256 - 1 / 2^80 := by
  have hP : 4 < PP L := lt_of_le_of_lt hL (PP_gt L)
  have hL1 : 1 ≤ L := by omega
  have hP4 : 4 ≤ PP L := by omega
  have hden : 0 < denominator rts L := denominator_pos hL rts
  have hLq : (0 : ℚ) < (L : ℚ) - 1 := by
    have h : (1 : ℚ) < (L : ℚ) := by exact_mod_cast (show 1 < L by omega)
    linarith
  have hPq : (0 : ℚ) < (PP L : ℚ) - 4 := by
    have h : (4 : ℚ) < (PP L : ℚ) := by exact_mod_cast hP
    linarith
  have hdq : (0 : ℚ) < (d : ℚ) := by exact_mod_cast hd
  have hDq : (0 : ℚ) < (denominator rts L : ℚ) := by exact_mod_cast hden
  have hdenQ : (0 : ℚ) < (d : ℚ) * ((PP L : ℚ) - 4) *
      (denominator rts L : ℚ) * ((L : ℚ)-1)^c :=
    mul_pos (mul_pos (mul_pos hdq hPq) hDq) (pow_pos hLq _)
  have hscale : (0 : ℚ) < ((256 * 2^80 : ℕ) : ℚ) := by norm_num
  have hconst : (459 : ℚ) / 256 - 1 / 2^80 =
      ((459 * 2^80 - 256 : ℕ) : ℚ) / ((256 * 2^80 : ℕ) : ℚ) := by norm_num
  have hnat : n * PP L * numerator rts L * (L+1)^c * (256*2^80) ≤
      d * (PP L-4) * denominator rts L * (L-1)^c * (459*2^80-256) := by
    simpa only [tailOK, S17FastLog.fastLog_eq, PP, decide_eq_true_eq] using hok
  have hrat : (n : ℚ) * (PP L : ℚ) * (numerator rts L : ℚ) *
      ((L : ℚ)+1)^c * ((256*2^80 : ℕ) : ℚ) ≤
      (d : ℚ) * ((PP L : ℚ)-4) * (denominator rts L : ℚ) *
      ((L : ℚ)-1)^c * ((459*2^80-256 : ℕ) : ℚ) := by
    have hh : ((n * PP L * numerator rts L * (L+1)^c * (256*2^80) : ℕ) : ℚ) ≤
        ((d * (PP L-4) * denominator rts L * (L-1)^c * (459*2^80-256) : ℕ) : ℚ) :=
      Nat.cast_le.mpr hnat
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one,
      Nat.cast_sub hP4, Nat.cast_sub hL1, Nat.cast_ofNat] using hh
  rw [list_g_ratio hL, mm, mf, hh, div_pow, hconst]
  have hid : (n : ℚ) / d * ((numerator rts L : ℚ) / (denominator rts L : ℚ)) *
      ((PP L : ℚ) / ((PP L : ℚ)-4)) * (((L : ℚ)+1)^c / ((L : ℚ)-1)^c) =
      ((n : ℚ) * (PP L : ℚ) * (numerator rts L : ℚ) * ((L : ℚ)+1)^c) /
      ((d : ℚ) * ((PP L : ℚ)-4) * (denominator rts L : ℚ) * ((L : ℚ)-1)^c) := by
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  rw [hid]
  apply (div_le_div_iff₀ hdenQ hscale).mpr
  calc _ ≤ (d : ℚ) * ((PP L : ℚ)-4) * (denominator rts L : ℚ) *
        ((L : ℚ)-1)^c * ((459*2^80-256 : ℕ) : ℚ) := hrat
    _ = _ := mul_comm _ _

end Seed17Search

namespace Seed17Search

open Finset Seed17Forest

def limit : ℚ := 459/256 - 1/2^80

theorem tail_closes {Q : Finset ℕ} (h : Config Q) {required L c n d : ℕ}
    {rts : List ℕ} {seen : Bool} (i : Inv Q required L rts c n d seen)
    (ht : tailOK rts c n d L = true) : rho Q ≤ limit := by
  obtain ⟨hρ, hd⟩ := i.rho_eq h
  have hb := tail_bound h _ L c i.hL le_rfl (i.tail_budget h)
  have hr : roots Q L = rts.toFinset := by
    ext r
    simpa only [List.mem_toFinset] using (i.mem r).symm
  rw [hr, List.prod_toFinset _ i.nodup, hρ] at hb
  exact hb.trans (tailOK_sound i.hL hd ht)

lemma ratio_over {n d : ℕ} (hd : 0 < d) (hr : 459*d < 256*n) :
    (459:ℚ)/256 < (n:ℚ)/d := by
  have hdq : (0:ℚ) < d := by exact_mod_cast hd
  have hrq : (459:ℚ)*d < 256*n := by exact_mod_cast hr
  apply (div_lt_div_iff₀ (by norm_num) hdq).mpr
  nlinarith

lemma ratio_below {n d : ℕ} (hd : 0 < d)
    (hr : ¬ (459*2^80-256)*d ≤ (256*2^80)*n) :
    (n:ℚ)/d < limit := by
  have hdq : (0:ℚ) < d := by exact_mod_cast hd
  have hrq : (256*(2:ℚ)^80)*n < (459*(2:ℚ)^80-256)*d := by
    norm_num at hr ⊢
    exact_mod_cast hr
  unfold limit
  rw [div_lt_iff₀ hdq]
  norm_num at hrq ⊢
  linarith

theorem run_contradiction {Q : Finset ℕ} (h : Config Q) {required : ℕ}
    (hp : required = 0 ∨ required ∈ Q) (hban : ∀ x ∈ Q, x ∉ [2,3,17,23,137,547])
    (hpass : ∀ x ∈ Q, primePass x = true)
    (hlo : limit < rho Q) (hhi : rho Q ≤ (459:ℚ)/256) :
    ∀ fuel rts c L n d seen,
      Inv Q required L rts c n d seen →
      run required fuel rts c L n d seen = true → False := by
  intro fuel
  induction fuel with
  | zero =>
    intro rts c L n d seen i hr
    simp only [run, Bool.false_eq_true] at hr
  | succ fuel ih =>
    intro rts c L n d seen i hr
    obtain ⟨hρ, hd⟩ := i.rho_eq h
    have hmon : rho (below Q L) ≤ rho Q := rho_mono (Finset.filter_subset _ _)
    rw [run] at hr
    simp only [force_eq] at hr
    by_cases hstop : (!seen && decide (required < L) || decide (459*d < 256*n)) = true
    · simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
        decide_eq_true_eq] at hstop
      rcases hstop with ⟨hs, hreq⟩ | hbig
      · have hs' := i.hs.mpr (hp.elim Or.inl (fun hm => Or.inr (mem_below.mpr ⟨hm, hreq⟩)))
        simp [hs] at hs'
      · have hg := ratio_over hd hbig
        rw [← hρ] at hg
        exact (not_lt_of_ge (hmon.trans hhi)) hg
    rw [if_neg hstop] at hr
    by_cases hnear : (459*2^80-256)*d ≤ (256*2^80)*n
    · rw [if_pos hnear] at hr
      cases hr
    rw [if_neg hnear] at hr
    by_cases htail : tailOK rts c n d L = true
    · exact (not_le_of_gt hlo) (tail_closes h i htail)
    rw [if_neg htail] at hr
    have hpartial : (n:ℚ)/d < limit := ratio_below hd hnear
    cases hu : upper rts c n d 100 (2*L) with
    | none => simp [hu] at hr
    | some hi =>
      simp only [hu] at hr
      let X := refineUpper rts c n d 2 (max L (hi/2)) hi
      change (if X < L || !tailOK rts c n d X then false else _) = true at hr
      by_cases hguard : (decide (X < L) || !tailOK rts c n d X) = true
      · rw [if_pos hguard] at hr
        cases hr
      rw [if_neg hguard] at hr
      have hXL : L ≤ X := by
        by_contra hn
        exact hguard (by simp [show X < L by omega])
      have hTX : tailOK rts c n d X = true := by
        cases ht : tailOK rts c n d X
        · exact False.elim (hguard (by simp [ht]))
        · rfl
      have hne : (Q.filter (L ≤ ·)).Nonempty := by
        by_contra hn
        have he : Q.filter (L ≤ ·) = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
        have hb : below Q L = Q := by
          ext y
          rw [mem_below]
          constructor
          · exact And.left
          · intro hy
            refine ⟨hy, ?_⟩
            by_contra hyL
            have hym : y ∈ Q.filter (L ≤ ·) := mem_filter.mpr ⟨hy, by omega⟩
            rw [he] at hym
            exact notMem_empty y hym
        rw [hb] at hρ
        linarith
      let x := (Q.filter (L ≤ ·)).min' hne
      have hxF : x ∈ Q.filter (L ≤ ·) := Finset.min'_mem _ hne
      have hx : x ∈ Q := (mem_filter.mp hxF).1
      have hLx : L ≤ x := (mem_filter.mp hxF).2
      have hmin : ∀ y ∈ Q, L ≤ y → x ≤ y :=
        fun y hy hLy => Finset.min'_le _ y (mem_filter.mpr ⟨hy,hLy⟩)
      have hxX : x ≤ X := by
        by_contra hn
        have iX := i.advance hXL (fun y hy hLy => le_trans (by omega) (hmin y hy hLy))
        exact (not_le_of_gt hlo) (tail_closes h iX hTX)
      let Y := if seen then X else min X required
      have hxY : x ≤ Y := by
        cases hs : seen
        · have hpQ : required ∈ Q := by
            rcases hp with hz | hm
            · have hs' := i.hs.mpr (Or.inl hz)
              simp [hs] at hs'
            · exact hm
          have hreqL : L ≤ required := by
            by_contra hn
            have hs' := i.hs.mpr (Or.inr (mem_below.mpr ⟨hpQ, by omega⟩))
            simp [hs] at hs'
          have hxreq := hmin required hpQ hreqL
          simpa [Y,hs] using le_min hxX hxreq
        · simpa [Y,hs] using hxX
      obtain ⟨S, hScand, hSkids⟩ := next_candidate h i hx hLx hmin hxY (hban x hx) (hpass x hx)
      have hnext := (List.all_eq_true.mp hr) _ hScand
      dsimp only at hnext
      have inext := i.step h hx hLx hmin hSkids rfl
      exact ih _ _ _ _ _ _ inext hnext

lemma init_global {Q : Finset ℕ} (h : Config Q) :
    Inv Q 0 5 [] 3 1 1 true := by
  have hb : below Q 5 = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro q hq
    obtain ⟨hqQ, hq5⟩ := mem_below.mp hq
    have hq2 := (h.prime q hqQ).two_le
    have hq3 := h.ne_three q hqQ
    obtain ⟨a, ha⟩ := h.odd hqQ
    omega
  refine ⟨by simp, ?_, ?_, ?_, ?_, ?_, by omega⟩
  · intro r
    simp [roots,hb]
  · rw [hb]; simp
  · rw [hb]; simp
  · rw [hb]; simp
  · simp

theorem run_gap_global {Q : Finset ℕ} (h : Config Q)
    (hban : ∀ x ∈ Q, x ∉ [2,3,17,23,137,547])
    (hpass : ∀ x ∈ Q, primePass x = true)
    (hhi : rho Q ≤ (459:ℚ)/256)
    {fuel : ℕ} (hr : run 0 fuel [] 3 5 1 1 true = true) : rho Q ≤ limit := by
  by_contra hn
  exact run_contradiction h (Or.inl rfl) hban hpass (lt_of_not_ge hn) hhi
    fuel [] 3 5 1 1 true (init_global h) hr

end Seed17Search

namespace Seed17Forest

open Finset

lemma Config.of_dvd {Q : Finset ℕ} {a : ℕ}
    (hQ : ∀ p ∈ Q, p.Prime ∧ p ≠ 2 ∧ p ≠ 3)
    (hdvd : (∏ p ∈ Q, (p + 1)) ∣ 2 ^ a * 3 ^ 3 * (∏ p ∈ Q, p)) : Config Q := by
  have hsquarefree : Squarefree (∏ p ∈ Q, p) := by
    refine Finset.squarefree_prod_of_pairwise_isCoprime (fun p hp q hq hpq => ?_)
      (fun p hp => (hQ p hp).1.squarefree)
    change IsRelPrime p q
    rw [← Nat.coprime_iff_isRelPrime]
    exact (Nat.coprime_primes (hQ p hp).1 (hQ q hq).1).mpr hpq
  have hcop : ∀ q, q.Prime → q ≠ 2 → q ≠ 3 → Nat.Coprime q (2 ^ a * 3 ^ 3) := by
    intro q hq hq2 hq3
    apply Nat.Coprime.mul_right
    · exact ((Nat.coprime_primes hq Nat.prime_two).mpr hq2).pow_right a
    · exact ((Nat.coprime_primes hq Nat.prime_three).mpr hq3).pow_right 3
  have hP0 : (∏ p ∈ Q, p) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun p hp => (hQ p hp).1.ne_zero)
  have hN0 : (∏ p ∈ Q, (p + 1)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun p hp => Nat.succ_ne_zero p)
  have h3 : (∏ p ∈ Q, p).factorization 3 = 0 := by
    rw [Nat.factorization_prod_apply (fun p hp => (hQ p hp).1.ne_zero)]
    apply Finset.sum_eq_zero
    intro p hp
    rw [(hQ p hp).1.factorization]
    simp [(hQ p hp).2.2]
  have hbudget : (∑ p ∈ Q, (p + 1).factorization 3) ≤ 3 := by
    have hfac := (Nat.factorization_le_iff_dvd hN0
      (mul_ne_zero (mul_ne_zero (by positivity) (by positivity)) hP0)).mpr hdvd 3
    rw [Nat.factorization_prod_apply (fun p hp => Nat.succ_ne_zero p)] at hfac
    rw [Nat.factorization_mul (mul_ne_zero (by positivity) (by positivity)) hP0,
      Nat.factorization_mul (by positivity) (by positivity)] at hfac
    rw [Nat.prime_two.factorization_pow, Nat.prime_three.factorization_pow] at hfac
    simpa [h3] using hfac
  refine ⟨fun p hp => (hQ p hp).1, fun p hp => (hQ p hp).2.1,
    fun p hp => (hQ p hp).2.2, ?_, ?_, hbudget⟩
  · intro x hx q hq hq2 hq3 hqx
    have hd : q ∣ 2 ^ a * 3 ^ 3 * (∏ p ∈ Q, p) :=
      (hqx.trans (dvd_prod_of_mem (fun x : ℕ => x + 1) hx)).trans hdvd
    have hdQ := (hcop q hq hq2 hq3).dvd_of_dvd_mul_left hd
    obtain ⟨p, hp, hqp⟩ := (hq.prime.dvd_finsetProd_iff (fun p : ℕ => p)).mp hdQ
    have he := (Nat.prime_dvd_prime_iff_eq hq (hQ p hp).1).mp hqp
    exact he ▸ hp
  · intro q hq hq2 hq3 hqq
    have hdQ := ((hcop q hq hq2 hq3).pow_left 2).dvd_of_dvd_mul_left (hqq.trans hdvd)
    rw [pow_two] at hdQ
    exact hq.ne_one (Nat.isUnit_iff.mp (hsquarefree q hdQ))

end Seed17Forest

namespace Seed17Forest

open Finset

lemma rho_mul_prod (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime) :
    rho Q * ((∏ p ∈ Q, p : ℕ) : ℚ) = ((∏ p ∈ Q, (p + 1) : ℕ) : ℚ) := by
  unfold rho
  rw [Nat.cast_prod, Nat.cast_prod, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro p hp
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast (hQ p hp).ne_zero
  rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, one_div, inv_mul_cancel₀ hp0]

lemma window_rho {Q : Finset ℕ} (hQ : ∀ p ∈ Q, p.Prime)
    (hhi : 256 * (∏ p ∈ Q, (p + 1)) < 459 * (∏ p ∈ Q, p))
    (hlo : (2 ^ 90 - 1) * 459 * (∏ p ∈ Q, p) ≤
      2 ^ 90 * 256 * (∏ p ∈ Q, (p + 1))) :
    (459 : ℚ) / 256 - 1 / 2 ^ 80 < rho Q ∧ rho Q < (459 : ℚ) / 256 := by
  have hD : (0 : ℚ) < ((∏ p ∈ Q, p : ℕ) : ℚ) := by
    exact_mod_cast (Finset.prod_pos fun p hp => (hQ p hp).pos)
  have he := rho_mul_prod Q hQ
  have hu : (256 : ℚ) * ((∏ p ∈ Q, (p + 1) : ℕ) : ℚ) <
      459 * ((∏ p ∈ Q, p : ℕ) : ℚ) := by exact_mod_cast hhi
  have hl : ((2 : ℚ) ^ 90 - 1) * 459 * ((∏ p ∈ Q, p : ℕ) : ℚ) ≤
      (2 : ℚ) ^ 90 * 256 * ((∏ p ∈ Q, (p + 1) : ℕ) : ℚ) := by
    have hh : (((2 ^ 90 - 1) * 459 * (∏ p ∈ Q, p) : ℕ) : ℚ) ≤
        ((2 ^ 90 * 256 * (∏ p ∈ Q, (p + 1)) : ℕ) : ℚ) := by
      exact_mod_cast hlo
    simpa only [Nat.cast_mul, Nat.cast_sub (by decide : 1 ≤ 2 ^ 90),
      Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] using hh
  rw [← he] at hu hl
  constructor
  · norm_num1 at hl ⊢
    nlinarith
  · nlinarith

end Seed17Forest

namespace Seed17Forest

open Finset

lemma user_data {Q : Finset ℕ}
    (hQ : ∀ p ∈ Q, p.Prime ∧ 3 < p ∧ p ∉ ({17, 23, 137, 547} : Finset ℕ))
    (hdvd : ∃ a : ℕ, (∏ p ∈ Q, (p + 1)) ∣ 2 ^ a * 3 ^ 3 * (∏ p ∈ Q, p)) :
    Config Q ∧ (∀ p ∈ Q, p ∉ [2, 3, 17, 23, 137, 547]) := by
  obtain ⟨a, ha⟩ := hdvd
  constructor
  · apply Config.of_dvd (a := a) _ ha
    intro p hp
    have h := hQ p hp
    exact ⟨h.1, by omega, by omega⟩
  · intro p hp hb
    obtain ⟨_, hgt, hf⟩ := hQ p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | omega | exact hf (by simp)

end Seed17Forest

namespace Seed17Search

open Finset Seed17Forest

lemma h2_below {Q : Finset ℕ}
    (allowed : ∀ p ∈ Q, p.Prime ∧ 3 < p ∧ p ∉ ({17,23,137,547} : Finset ℕ))
    (known : ({5,7,11,13,19} : Finset ℕ) ⊆ Q) :
    below Q 20 = {5,7,11,13,19} := by
  ext p
  constructor
  · intro hp
    obtain ⟨hpQ,hp20⟩ := mem_below.mp hp
    obtain ⟨hprime,hgt,hban⟩ := allowed p hpQ
    interval_cases p <;> try omega
    all_goals norm_num at hprime
    all_goals norm_num at hban
    all_goals norm_num
  · intro hp
    exact mem_below.mpr ⟨known hp, by
      simp only [Finset.mem_insert,Finset.mem_singleton] at hp
      rcases hp with rfl|rfl|rfl|rfl|rfl <;> norm_num⟩

lemma h2_roots {Q : Finset ℕ}
    (allowed : ∀ p ∈ Q, p.Prime ∧ 3 < p ∧ p ∉ ({17,23,137,547} : Finset ℕ))
    (known : ({5,7,11,13,19} : Finset ℕ) ⊆ Q) :
    roots Q 20 = {19,13,11} := by
  rw [roots, h2_below allowed known]
  decide

lemma h2_initial {Q : Finset ℕ}
    (allowed : ∀ p ∈ Q, p.Prime ∧ 3 < p ∧ p ∉ ({17,23,137,547} : Finset ℕ))
    (known : ({5,7,11,13,19} : Finset ℕ) ⊆ Q) :
    Inv Q 0 20 [19,13,11] 1 161280 95095 true := by
  have hb := h2_below allowed known
  have hr := h2_roots allowed known
  refine ⟨by decide, ?_, ?_, ?_, ?_, ?_, by omega⟩
  · intro r
    simp [hr]
  · rw [hb]
    decide
  · rw [hb]
    decide
  · rw [hb]
    have h6 : (6 : ℕ).factorization 3 = 1 := by
      rw [show 6 = 2 * 3 by decide,
        Nat.factorization_mul (by decide : 2 ≠ 0) (by decide : 3 ≠ 0)]
      simp [Nat.prime_two.factorization, Nat.prime_three.factorization]
    have h12 : (12 : ℕ).factorization 3 = 1 := by
      rw [show 12 = 2 * 6 by decide,
        Nat.factorization_mul (by decide : 2 ≠ 0) (by decide : 6 ≠ 0)]
      simp [Nat.prime_two.factorization, h6]
    have h8 := Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 3 ∣ 8)
    have h14 := Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 3 ∣ 14)
    have h20 := Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 3 ∣ 20)
    norm_num [h6, h12, h8, h14, h20]
  · simp

lemma h2_window_impossible {Q : Finset ℕ}
    (allowed : ∀ p ∈ Q, p.Prime ∧ 3 < p ∧ p ∉ ({17,23,137,547} : Finset ℕ))
    (known : ({5,7,11,13,19} : Finset ℕ) ⊆ Q)
    (hdvd : ∃ a : ℕ, (∏ p ∈ Q, (p + 1)) ∣ 2 ^ a * 3 ^ 3 * (∏ p ∈ Q, p))
    (hhi : 256 * (∏ p ∈ Q, (p + 1)) < 459 * (∏ p ∈ Q, p))
    (hlo : (2 ^ 90 - 1) * 459 * (∏ p ∈ Q, p) ≤
      2 ^ 90 * 256 * (∏ p ∈ Q, (p + 1)))
    {fuel : ℕ} (hcheck : run 0 fuel [19,13,11] 1 20 161280 95095 true = true) :
    False := by
  obtain ⟨hc, hb⟩ := user_data allowed hdvd
  obtain ⟨hl, hu⟩ := window_rho (fun p hp => (allowed p hp).1) hhi hlo
  exact run_contradiction hc (Or.inl rfl) hb
    (fun p hp => S17FilterData.primePass_true (allowed p hp).1) hl hu.le
    fuel [19,13,11] 1 20 161280 95095 true (h2_initial allowed known) hcheck

end Seed17Search

namespace S17ChunkCore

variable {S : Type}

def eval (g : S → Bool) : Option (List (Option S)) → Bool
  | none => false
  | some l => l.all fun
    | none => true
    | some s => g s

def walk (step : S → Option (List (Option S))) : Nat → S → Bool
  | 0, _ => false
  | fuel+1, s => eval (walk step fuel) (step s)

def cut (step : S → Option (List (Option S))) (hole : S → Bool) : Nat → S → Bool
  | 0, _ => false
  | fuel+1, s => if hole s then true else eval (cut step hole fuel) (step s)

lemma eval_mono {f g : S → Bool} (h : ∀ s, f s = true → g s = true)
    {o : Option (List (Option S))} (ho : eval f o = true) : eval g o = true := by
  cases o with
  | none => simp [eval] at ho
  | some l =>
    rw [eval, List.all_eq_true] at ho ⊢
    intro o hom
    cases o with
    | none => rfl
    | some s => exact h s (ho _ hom)

lemma walk_mono_one (step : S → Option (List (Option S))) :
    ∀ fuel s, walk step fuel s = true → walk step (fuel+1) s = true := by
  intro fuel
  induction fuel with
  | zero => intro s hs; simp [walk] at hs
  | succ fuel ih =>
    intro s hs
    rw [walk] at hs ⊢
    exact eval_mono ih hs

lemma walk_mono (step : S → Option (List (Option S))) {f g : Nat}
    (hfg : f ≤ g) {s : S} (hs : walk step f s = true) : walk step g s = true := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hfg
  clear hfg
  induction k with
  | zero => simpa using hs
  | succ k ih =>
    simpa only [Nat.add_assoc] using walk_mono_one step (f+k) s ih

lemma cut_extend (step : S → Option (List (Option S))) (hole : S → Bool)
    (F : Nat) (hholes : ∀ s, hole s = true → walk step F s = true) :
    ∀ fuel s, cut step hole fuel s = true → walk step (fuel+F) s = true := by
  intro fuel
  induction fuel with
  | zero => intro s hs; simp [cut] at hs
  | succ fuel ih =>
    intro s hs
    rw [cut] at hs
    by_cases hh : hole s = true
    · exact walk_mono step (by omega) (hholes s hh)
    · rw [if_neg hh] at hs
      have he := eval_mono ih hs
      rw [show fuel+1+F = (fuel+F)+1 by omega, walk]
      exact he

lemma walk_eq (step : S → Option (List (Option S))) (run : Nat → S → Bool)
    (hzero : ∀ s, run 0 s = false)
    (hsucc : ∀ fuel s, run (fuel+1) s = eval (run fuel) (step s)) :
    ∀ fuel s, walk step fuel s = run fuel s := by
  intro fuel
  induction fuel with
  | zero => intro s; rw [walk, hzero]
  | succ fuel ih =>
    intro s
    rw [walk, hsucc]
    have hf : walk step fuel = run fuel := funext ih
    rw [hf]

end S17ChunkCore

namespace Seed17Search

def forceList {α : Type} (xs : List Nat) (f : List Nat → α) : α :=
  match xs with
  | [] => f []
  | x :: xs => force x fun x => forceList xs fun xs => f (x :: xs)

@[simp] theorem forceList_eq {α : Type} (xs : List Nat) (f : List Nat → α) :
    forceList xs f = f xs := by
  induction xs generalizing f with
  | nil => rfl
  | cons x xs ih =>
    rw [forceList, force_eq]
    exact ih (fun ys => f (x :: ys))

structure State where
  rts : List Nat
  c : Nat
  L : Nat
  n : Nat
  d : Nat
  seen : Bool

def runState (required fuel : Nat) (s : State) : Bool :=
  run required fuel s.rts s.c s.L s.n s.d s.seen

def oneStep (required : Nat) : State → Option (List (Option State))
  | ⟨rts, c, L, n, d, seen⟩ =>
    force n fun n => force d fun d => force L fun L => force c fun c =>
    forceList rts fun rts =>
    if (!seen && required < L) || 459*d < 256*n then some [] else
    if (459*2^80-256)*d ≤ (256*2^80)*n then none else
    if tailOK rts c n d L then some [] else
    match upper rts c n d 100 (2*L) with
    | none => none
    | some hi =>
      force (refineUpper rts c n d 2 (max L (hi/2)) hi) fun X =>
      if X < L || !tailOK rts c n d X then none else
      let X := if seen then X else min X required
      some ((candidates rts c L X).map fun (q,j,S) =>
        let rts' := q :: rts.filter (fun r => !S.contains r)
        some ⟨rts', c-j, q+1, n*(q+1), d*q, seen || q == required⟩)

def evalStep (required fuel : Nat) : Option (List (Option State)) → Bool
  | none => false
  | some l => l.all fun
    | none => true
    | some s => runState required fuel s

lemma step_all {α : Type} (l : List α) (b : α → Prop) [DecidablePred b] (f : α → State)
    (required fuel : Nat) :
    evalStep required fuel (some (l.map fun x => if b x then none else some (f x))) =
      l.all (fun x => if b x then true else runState required fuel (f x)) := by
  simp only [evalStep, List.all_map]
  congr 1
  funext x
  dsimp only [Function.comp_def]
  by_cases h : b x <;> simp only [h, ↓reduceIte]

lemma run_succ_eq (required fuel : Nat) (s : State) :
    runState required (fuel+1) s = evalStep required fuel (oneStep required s) := by
  cases s with
  | mk rts c L n d seen =>
    simp only [runState, run, oneStep, force_eq, forceList_eq]
    split_ifs <;> try rfl
    all_goals
      cases hu : upper rts c n d 100 (2*L) with
      | none => rfl
      | some hi =>
        dsimp only
        split_ifs <;> try rfl
        simp only [evalStep, List.all_map, runState, Function.comp_def]

lemma walk_eq_runState (required fuel : Nat) (s : State) :
    S17ChunkCore.walk (oneStep required) fuel s = runState required fuel s := by
  apply S17ChunkCore.walk_eq (oneStep required) (runState required)
  · intro s
    rfl
  · intro fuel s
    have he : evalStep required fuel = S17ChunkCore.eval (runState required fuel) := by
      funext o
      cases o with
      | none => rfl
      | some l =>
        simp only [evalStep, S17ChunkCore.eval]
        congr 1
        funext x
        cases x <;> rfl
    rw [← he]
    exact run_succ_eq required fuel s

end Seed17Search

namespace Seed17Search

def eqRoots : List Nat → List Nat → Bool
  | [], [] => true
  | x :: xs, y :: ys => Bool.and (Nat.beq x y) (eqRoots xs ys)
  | _, _ => false

lemma eqRoots_iff (xs ys : List Nat) : eqRoots xs ys = true ↔ xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [eqRoots]
  | cons x xs ih =>
    cases ys with
    | nil => simp [eqRoots]
    | cons y ys => simp only [eqRoots, Bool.and_eq_true, Nat.beq_eq, ih, List.cons.injEq]

lemma bool_eq_iff (a b : Bool) : cond a b (Bool.not b) = true ↔ a = b := by
  cases a <;> cases b <;> decide

def eqState (s t : State) : Bool :=
  Bool.and (eqRoots s.rts t.rts)
    (Bool.and (Nat.beq s.c t.c)
      (Bool.and (Nat.beq s.L t.L)
        (Bool.and (Nat.beq s.n t.n)
          (Bool.and (Nat.beq s.d t.d) (cond s.seen t.seen (Bool.not t.seen))))))

lemma eqState_iff (s t : State) : eqState s t = true ↔ s = t := by
  cases s
  cases t
  simp only [eqState, Bool.and_eq_true, Nat.beq_eq, eqRoots_iff, bool_eq_iff,
    State.mk.injEq]

def hole (holes : List State) (s : State) : Bool := holes.any (eqState s)

lemma hole_iff (holes : List State) (s : State) : hole holes s = true ↔ s ∈ holes := by
  simp only [hole, List.any_eq_true, eqState_iff]
  constructor
  · rintro ⟨t, ht, hst⟩
    exact hst ▸ ht
  · intro hs
    exact ⟨s, hs, rfl⟩

lemma cut_extend_list (step : State → Option (List (Option State)))
    (holes : List State) (F : Nat)
    (hholes : ∀ s ∈ holes, S17ChunkCore.walk step F s = true)
    (fuel : Nat) (s : State)
    (hc : S17ChunkCore.cut step (hole holes) fuel s = true) :
    S17ChunkCore.walk step (fuel+F) s = true := by
  exact S17ChunkCore.cut_extend step (hole holes) F
    (fun t ht => hholes t ((hole_iff holes t).mp ht)) fuel s hc

def stateOf (selected roots : List Nat) (c : Nat) (seen : Bool) : State :=
  ⟨roots, c, Nat.succ (selected.foldl max 4),
    (selected.map Nat.succ).foldl Nat.mul 1,
    selected.foldl Nat.mul 1, seen⟩

end Seed17Search

namespace Seed17Search

def allSubsets (bound : Nat) : List Nat → Nat → List Nat →
    (Nat × List Nat → Bool) → Bool
  | [], D, S, f => f (D,S)
  | r :: rs, D, S, f =>
    force D fun D =>
    allSubsets bound rs D S f &&
      (if 2*D*r ≤ bound+1 then allSubsets bound rs (D*r) (r::S) f else true)

lemma allSubsets_eq (bound : Nat) (rs : List Nat) (D : Nat) (S : List Nat)
    (f : Nat × List Nat → Bool) :
    allSubsets bound rs D S f = (subsets bound rs D S).all f := by
  induction rs generalizing D S with
  | nil => simp [allSubsets, subsets]
  | cons r rs ih =>
    simp only [allSubsets, subsets, force_eq, List.all_append, ih]
    split_ifs <;> rfl

def allCandidates (rts : List Nat) (c L X : Nat)
    (f : Nat × Nat × List Nat → Bool) : Bool :=
  allSubsets X rts 1 [] fun (D, S) =>
    (List.range (c+1)).all fun j =>
      force (3^j*D) fun m =>
      force (S17FastLog.fastLog ((L+1)/m)) fun lo =>
      (List.range (S17FastLog.fastLog ((X+1)/m) + 1 - lo)).all fun i =>
        force (lo+i) fun b =>
        force (2^b*m-1) fun q =>
        if b > 0 && L ≤ q && q ≤ X &&
            !([2,3,17,23,137,547].contains q) &&
            primePass q then f (q,j,S) else true

lemma allCandidates_eq (rts : List Nat) (c L X : Nat)
    (f : Nat × Nat × List Nat → Bool) :
    allCandidates rts c L X f = (candidates rts c L X).all f := by
  simp only [allCandidates, allSubsets_eq, candidates, force_eq,
    List.all_flatMap, List.all_filterMap]
  congr 1
  funext ds
  rcases ds with ⟨D, S⟩
  congr 1
  funext j
  congr 1
  funext i
  split_ifs <;> rfl

def runH (required : Nat) (hole : State → Bool) :
    Nat → List Nat → Nat → Nat → Nat → Nat → Bool → Bool
  | 0, _, _, _, _, _, _ => false
  | fuel+1, rts, c, L, n, d, seen =>
    force n fun n => force d fun d => force L fun L => force c fun c =>
    forceList rts fun rts =>
    if hole ⟨rts,c,L,n,d,seen⟩ then true else
    if (!seen && required < L) || 459*d < 256*n then true else
    if (459*2^80-256)*d ≤ (256*2^80)*n then false else
    if tailOK rts c n d L then true else
    match upper rts c n d 100 (2*L) with
    | none => false
    | some hi =>
      force (refineUpper rts c n d 2 (max L (hi/2)) hi) fun X =>
      if X < L || !tailOK rts c n d X then false else
      let X := if seen then X else min X required
      allCandidates rts c L X fun (q,j,S) =>
        let rts' := q :: rts.filter (fun r => !S.contains r)
        runH required hole fuel rts' (c-j) (q+1) (n*(q+1)) (d*q)
          (seen || q == required)

lemma eval_map_ite {α : Type} (l : List α) (b : α → Prop)
    [DecidablePred b] (f : α → State) (g : State → Bool) :
    S17ChunkCore.eval g (some (l.map fun x => if b x then none else some (f x))) =
      l.all (fun x => if b x then true else g (f x)) := by
  simp only [S17ChunkCore.eval, List.all_map]
  congr 1
  funext x
  dsimp only [Function.comp_def]
  by_cases h : b x <;> simp only [h, ↓reduceIte]

lemma runH_succ_eq (required : Nat) (hole : State → Bool) (fuel : Nat) (s : State) :
    runH required hole (fuel+1) s.rts s.c s.L s.n s.d s.seen =
      if hole s then true else S17ChunkCore.eval
        (fun t => runH required hole fuel t.rts t.c t.L t.n t.d t.seen)
        (oneStep required s) := by
  cases s with
  | mk rts c L n d seen =>
    simp only [runH, oneStep, force_eq, forceList_eq]
    split_ifs <;> try rfl
    all_goals
      cases hu : upper rts c n d 100 (2*L) with
      | none => rfl
      | some hi =>
        dsimp only
        split_ifs <;> try rfl
        rw [allCandidates_eq]
        simp only [S17ChunkCore.eval, List.all_map, Function.comp_def]

lemma cut_eq_runH (required : Nat) (hole : State → Bool) (fuel : Nat) (s : State) :
    S17ChunkCore.cut (oneStep required) hole fuel s =
      runH required hole fuel s.rts s.c s.L s.n s.d s.seen := by
  induction fuel generalizing s with
  | zero => rfl
  | succ fuel ih =>
    rw [S17ChunkCore.cut, runH_succ_eq required hole fuel s]
    have hf : S17ChunkCore.cut (oneStep required) hole fuel =
        fun t => runH required hole fuel t.rts t.c t.L t.n t.d t.seen := funext ih
    rw [hf]

end Seed17Search

namespace S17BoolCompute
open Seed17Search

def maxB (a b : Nat) : Nat := cond (Nat.ble a b) b a

def minB (a b : Nat) : Nat := cond (Nat.ble a b) a b

theorem ble_decide (a b : Nat) : Nat.ble a b = decide (a ≤ b) := by
  apply Bool.eq_iff_iff.mpr
  simp only [Nat.ble_eq, decide_eq_true_eq]

theorem blt_decide (a b : Nat) : Nat.blt a b = decide (a < b) := by
  apply Bool.eq_iff_iff.mpr
  simp only [Nat.blt_eq, decide_eq_true_eq]

theorem maxB_eq (a b : Nat) : maxB a b = max a b := by
  simp only [maxB, Bool.cond_eq_ite, Nat.ble_eq, Nat.max_def]

theorem minB_eq (a b : Nat) : minB a b = min a b := by
  simp only [minB, Bool.cond_eq_ite, Nat.ble_eq, Nat.min_def]

def numeratorB (rts : List Nat) (L : Nat) : Nat :=
  prod (rts.map fun r => maxB L (2*r-1) + 1)

def denominatorB (rts : List Nat) (L : Nat) : Nat :=
  prod (rts.map fun r => maxB L (2*r-1) - 1)

theorem numeratorB_eq (rts : List Nat) (L : Nat) : numeratorB rts L = numerator rts L := by
  simp only [numeratorB, numerator, maxB_eq]

theorem denominatorB_eq (rts : List Nat) (L : Nat) : denominatorB rts L = denominator rts L := by
  simp only [denominatorB, denominator, maxB_eq]

def tailOKB (rts : List Nat) (c n d L : Nat) : Bool :=
  force (2^(S17FastLog.fastLog L + 1)) fun P =>
  Nat.ble (n * P * numeratorB rts L * (L+1)^c * (256*2^80))
    (d * (P-4) * denominatorB rts L * (L-1)^c * (459*2^80-256))

theorem tailOKB_eq (rts : List Nat) (c n d L : Nat) :
    tailOKB rts c n d L = tailOK rts c n d L := by
  simp only [tailOKB, force_eq, numeratorB_eq, denominatorB_eq, ble_decide, tailOK]

def predictAuxB (k n d L : Nat) : Nat → Nat → Option Nat
  | 0, _ => none
  | fuel+1, P =>
    force P fun P =>
    force ((459*2^80-256)*d*(P-4) - (256*2^80)*n*P) fun g =>
    cond (g == 0) (predictAuxB k n d L fuel (2*P))
      (force ((2*k*(459*2^80-256)*d*(P-4)+g-1)/g-1) fun raw =>
      force (maxB L (maxB (P/2) raw)) fun X =>
      cond (Nat.blt X P) (some X) (predictAuxB k n d L fuel (2*P)))

theorem predictAuxB_eq (k n d L fuel P : Nat) :
    predictAuxB k n d L fuel P = predictAux k n d L fuel P := by
  induction fuel generalizing P with
  | zero => rfl
  | succ fuel ih =>
    simp only [predictAuxB, predictAux, force_eq, maxB_eq, Bool.cond_eq_ite,
      Nat.blt_eq, ih]

def upperB (rts : List Nat) (c n d fuel L : Nat) : Option Nat :=
  force (L/2) fun L =>
  force ((459*2^80-256)*d - (256*2^80)*n) fun gap =>
  force (2^(Nat.log2 (maxB L (4*(459*2^80-256)*d/gap+1)) + 1)) fun P =>
  predictAuxB (rts.length+c) n d L fuel P

theorem upperB_eq (rts : List Nat) (c n d fuel L : Nat) :
    upperB rts c n d fuel L = upper rts c n d fuel L := by
  simp only [upperB, upper, force_eq, maxB_eq, predictAuxB_eq]

def allSubsetsB (bound : Nat) : List Nat → Nat → List Nat →
    (Nat × List Nat → Bool) → Bool
  | [], D, S, f => f (D,S)
  | r :: rs, D, S, f =>
    force D fun D =>
    allSubsetsB bound rs D S f &&
      cond (Nat.ble (2*D*r) (bound+1))
        (allSubsetsB bound rs (D*r) (r::S) f) true

theorem allSubsetsB_eq (bound : Nat) (rs : List Nat) (D : Nat) (S : List Nat)
    (f : Nat × List Nat → Bool) :
    allSubsetsB bound rs D S f = allSubsets bound rs D S f := by
  induction rs generalizing D S with
  | nil => rfl
  | cons r rs ih =>
    simp only [allSubsetsB, allSubsets, force_eq, Bool.cond_eq_ite, Nat.ble_eq, ih]

def allCandidatesB (rts : List Nat) (c L X : Nat)
    (f : Nat × Nat × List Nat → Bool) : Bool :=
  allSubsetsB X rts 1 [] fun (D,S) =>
    (List.range (c+1)).all fun j =>
      force (3^j*D) fun m =>
      force (S17FastLog.fastLog ((L+1)/m)) fun lo =>
      (List.range (S17FastLog.fastLog ((X+1)/m)+1-lo)).all fun i =>
        force (lo+i) fun b =>
        force (2^b*m-1) fun q =>
        cond (Nat.blt 0 b && Nat.ble L q && Nat.ble q X &&
          !([2,3,17,23,137,547].contains q) && primePass q) (f (q,j,S)) true

theorem allCandidatesB_eq (rts : List Nat) (c L X : Nat)
    (f : Nat × Nat × List Nat → Bool) :
    allCandidatesB rts c L X f = allCandidates rts c L X f := by
  simp only [allCandidatesB, allSubsetsB_eq, allCandidates, ble_decide,
    blt_decide, Bool.cond_eq_ite]

def runHB (required : Nat) (hole : State → Bool) :
    Nat → List Nat → Nat → Nat → Nat → Nat → Bool → Bool
  | 0, _, _, _, _, _, _ => false
  | fuel+1, rts, c, L, n, d, seen =>
    force n fun n => force d fun d => force L fun L => force c fun c =>
    forceList rts fun rts =>
    cond (hole ⟨rts,c,L,n,d,seen⟩) true
      (cond ((!seen && Nat.blt required L) || Nat.blt (459*d) (256*n)) true
        (cond (Nat.ble ((459*2^80-256)*d) ((256*2^80)*n)) false
          (cond (tailOKB rts c n d L) true
            (match upperB rts c n d 100 (2*L) with
            | none => false
            | some hi =>
              force hi fun X =>
              cond (Nat.blt X L || !tailOKB rts c n d X) false
                (force (cond seen X (minB X required)) fun X =>
                allCandidatesB rts c L X fun (q,j,S) =>
                  let rts' := q :: rts.filter (fun r => !S.contains r)
                  runHB required hole fuel rts' (c-j) (q+1) (n*(q+1)) (d*q)
                    (seen || q == required))))))

theorem runHB_eq_runH (required : Nat) (hole : State → Bool)
    (fuel : Nat) (rts : List Nat) (c L n d : Nat) (seen : Bool) :
    runHB required hole fuel rts c L n d seen = runH required hole fuel rts c L n d seen := by
  induction fuel generalizing rts c L n d seen with
  | zero => rfl
  | succ fuel ih =>
    simp only [runHB, runH, force_eq, forceList_eq, tailOKB_eq, upperB_eq,
      refineUpper, minB_eq, Bool.cond_eq_ite, ble_decide, blt_decide,
      decide_eq_true_eq, allCandidatesB_eq, ih]

end S17BoolCompute

namespace Seed17H2Data
open Seed17Search

def primesCode : ℕ := 4017599375076250219047669543361957393320605260839518862200917776042083118227405597646846643973159737369775415444521513728510561826664403597565898599673877906638511399588757902289368531603385121133996321029319053837742637904541533306954907647164635317214479386822446088897016613996568053395575888175785994007675791856316590991532344135833473180811689822833014839278686974370311194800355008209460381930835115517578758186877183245449620919302689973183135454330274339802036231713394875705185491966740805889365932122372517663536513178840549599419754777239734269878476192398314632425682547664523224762418245816039183262265808650969147016750263940208609145080879193515948577532076311893297018169552041379741514924050857348566803373531285872327778919401423930185123415423391457918904770192150387260837581474905703311121982144869065997647813013361801810796819242859352219390653153089240524372404964491388723574726890355660795802148743322961837955501277136501110814519745723516705741047092480732108154084981471647767062161270471321858342111146704072192245107863222231562818044129183178981719124799974780877377423262990373166123216848808481902745486011492508720000925219171683137126025938656015378979703423153859354163143778459739466493055099134654146198067973041279267207851321231808865805390361238382760419984734236430919309618344612986977807527502502721611434668627869347558438369997073450599886452954839643728615924453146399603135523739031355231262624777276530080146592139583628786072529681100169855628863444459557803513052051443276412652311665228270579447126913894698510588178256255839533244998660603005441870333988305351306321116004667130289684690124494802364682203373101291736004243866853709966341539856819357125004770423284274661629737552415451281417826805643815092741733360452543797877624799263
def poolCode : ℕ := 4240511272109292050596075724832823382985490959690196721730986364690994671821546555498914932998909755460300408437709768246611842833000443406038135999750733381642798255755095016787531914346124080079546240070164753945632782931060740513254125391342719099370541837455414384320411179702284453237752132097756848490742653020208449381621603734529094344369381914980536194178603907329421374241355621987271910626055905009688727016734005681169666041425775326721212126330169796656438461840567493208159354404136509838132889325633713137596207572211752355789818942690354622683753767134139997333693196850771631000271144706883808426787505689489093511036466965778011671929525189784987705914970596876037955565272964917357797058229200984295020632703035505494415773573819791564760531089811661101786251932122189702920963584738519897964619743526263338922279138980581715312144334661316902547469268122234481263884423143675357622231136265768229707640416459186643628705872239671631814169095661814103239984351175232207663896518513482153007377065972620666300815159912533862401211647893591488505591851330632934140514546646902155586653716993228985039302320096630085153265929329734115272397398851388587092449273187406311192441661085757963009933759998156412182339409978934212000021013008127025560951443361520035751025921920997766826490548614521196063275682089930885717432132792301837998251287797228041187976111173134256755744473645875090137862844728610633230098988892855605985215727268953723456056681689030584842849591043283456421057109512653819581903216499337641502573223720175721330500703321525021314526562943585701072044235363955105387693379937633527560706570163721940890822928049987034385038708985104642732896564103691792072105049198499769064055453058832170036826403979997904323974441031485369456981598301528931742804675765880967455596806383113149611817307375172840071931940925636268697721381219055828999119718803577243822983597462974334473375916462056847430747264349624544270533858931338764251044370686508453980831871842786106285541688091990989196019314217528387290282319893993008864619673512959938600054672761058591419044566686567844212301966637779630122759176112211396369771228286648866367075145629135316755154973563240673078588333203119751761561476905508957499227859649658795834671415285496536468470641413416415437926506045334707536606286032174901131341793911380027950697777790116779166238529794182437477413162268480355235754738281866542743441913487229079121185978267507414093170457149618920346655984746669244664460255765712235447655159293193267593593892591823671958639245739827038453191915474281461164712192196870286675053534014956189705156530153618357965406595763971423579890213313569332196855607373290628843484313724638574787051331383413922883703931805132532708967557234899854678470844648251571048346645782336133889161401090908183368256356497284708493325530662835102277673484491994107120011448666438841638856046890110327415643021957106699896209515434948004059330475105809390580932042677759496265671303861999170126142600091782769907596345772924665222414310989100071013196319069974463764486803320322499333859471970808270144800676225589147437899053660603805627066250047648123574670456485700337024819626110942407762438035121149118699144859879355057525696780566528
def rowsCode : ℕ := 9356627082165902656726923706510794978466546941801456017173188829897945499764961055000270673996678265814743679288133476490083140549914499208043085368611252635514129787014035667851574254876473553411349230961004513507710703549543259837593087843979876596414539378198851069800658900398599964049288360024073115423025394831626531329736561288076286151522408129853320346123921769937190589088092997723913809310007471093003289371830332099968824669124536134465508838605795038976207291044015684642496882265021360674114162573563444937894781744513081919736180471447479372860671456701007493181480361323273236571073631801138525963661813958598656332432981906145597631273479409725260921811572037526152393925539861377276882367427829865067902520889672391910410801554007467700866123632380898336603083710792144399670117395137160321097554606298352816416390645594486289694579588047513159301539800351710767440448343112928733937557337084061975505433479546872425641714807500282832864780160225403850523557649804514122407892339030872396655515212452333150491769600025675922260030771396805817658516822839825762964843705241092040401018307410951438618064357744512895394405695234703722453891760440144024081818780274583639179884577561004370648030418716968560283009364093485141416073370207426770080370495730885340664178878120484605333171724967624583097244101900865229826625937528407052459086111421832034049323625766948850410094158148494284173060365683286271137731102841872042207266788021235453147987881974196461099043554910177727559056842241839758223922890385927620598641560938954589282338734917493292599081693833163648284433181209431993623379285789051457111827490708013562365116692139317971606520697958283309116172021966569393741231341511136452854110881511716363514506393138343174757963063415085572284004281932503834333280929889870544571845213056882570711346520973248886226547504005172992651700276667051080857567465713037124650274272602042914786551471822801869564282853529090863994731637046306699702164927250377448921135909957369653705056504048100114063640818362472106438083132541672895187373447867353808604049341973213236023917706664283404644285741936584598212572010005001898678611007145716819188590190897792530406445638480246296314812338622315529864211891657008217344955883953804503376973744701469796875229478446608051356980690804121174524601472037122088793512757358738292625804136028635774564543468748374183789720516208734695810524276590507825343607006735228970599352635263358927630233067734379104931560098641564242107972262069217664404384209746377632458280453616153177670857143455045064853183827609558115988056041065663303654508939709539363819255715188827673357319201514052981027530517942900182662147069877890179290914243997214597222773644790641177724771417893490056085133860034197696410897746116533079374749824910549477068761096686306598985875868802426152536567168509880103079422940300995015665978974095499877202838758381158275785576614273162801941846285550081914913585585621364479463597347463004761489727063721045036106620306320957750524696574320270188168423904418832217530881972638980320277993527007150218888572953523219827982832410713513846810164111354545937031367810584523996645659094862833853192215846293811106573615299573972227628655562862934114861794340626508069645268877499157512627614843896289267985719856795875371636208785300475010231815559350957042392665036053947877630673835174603035756875276271792147260713450344580624889963056116828503549242445496943477450063677069904793473253397737326221090517376306831303791285043805193490980029236956868115406284807
def childrenCode : ℕ := 275968085992392293109140255783595378336274316935743320119130267870961500052689850102199096300063444440733670353246256072419078809903504766367355342021408432905413693809171525239527501755008815656442666565306420332084329193573177568775656063757883806812923062807186395455086305124006543973951251797512917800166833473053973753307094737345935792919454356973838703489192096627624926043640029572572913518059767288846485175429228776972907418204642690729224446291577243307784476808666168986299699701096508310367962759122623244824825415923912782544123757538949395149317978692656484679760529854953414178397052328223998581404738049926989618588836296829879162941423116363259540567701121987935742355060371048735264312312292775778804342556115740511642955838402274633032402428855210066695747716539494124259765016536589229872680023982146576715916568659207641339728907665163562732344891685849041164155176029698048096884158042248382546874451408525420664512371643258956950939702701100166437096343671169393366585288432993244995115116348915777505015557972068446021505622703755855278688990356128197970322155228890112

def bits (code offset mask : ℕ) : ℕ := Nat.land (Nat.shiftRight code offset) mask

def getX : ℕ → ℕ → List ℕ
  | 0, _ => [19,13,11,7,5]
  | _, 0 => [19,13,11,7,5]
  | k+1, i+1 =>
    let r := bits poolCode (i*18) 262143
    bits primesCode ((r % 256)*32) 4294967295 :: getX k (r/256)

def row (i : ℕ) : ℕ := bits rowsCode (i*29) 536870911

def rowState (i : ℕ) : State :=
  let r := row i
  let xs := getX 64 (r % 1024)
  let roots := xs.filter (fun q => xs.all (fun p => (p+1) % q != 0))
  stateOf xs roots (bits r 10 1) true

def rowFuel (i : ℕ) : ℕ := bits (row i) 11 31

def children (i : ℕ) : List ℕ :=
  let r := row i
  let start := bits r 16 511
  (List.range (bits r 25 15)).map
    (fun j => bits childrenCode ((start+j)*9) 511)

def forceState {α : Type} (s : State) (f : State → α) : α :=
  forceList s.rts fun rs => force s.c fun c => force s.L fun l =>
  force s.n fun n => force s.d fun d => f ⟨rs,c,l,n,d,s.seen⟩

lemma forceState_eq {α : Type} (s : State) (f : State → α) : forceState s f = f s := by
  cases s
  simp only [forceState, forceList_eq, force_eq]

def forceStates {α : Type} : List State → (List State → α) → α
  | [], f => f []
  | s::ss, f => forceState s fun s => forceStates ss fun ss => f (s::ss)

lemma forceStates_eq {α : Type} (ss : List State) (f : List State → α) :
    forceStates ss f = f ss := by
  induction ss generalizing f with
  | nil => rfl
  | cons s ss ih =>
    rw [forceStates, forceState_eq]
    exact ih (fun xs => f (s::xs))

def rowCheck (i : ℕ) : Bool :=
  forceState (rowState i) fun s =>
  forceStates ((children i).map rowState) fun hs =>
  ((children i).all (fun j => Nat.blt j i) && Nat.ble (rowFuel i) 32) &&
    runH 0 (hole hs) (rowFuel i) s.rts s.c s.L s.n s.d s.seen

def rowCheckB (i : ℕ) : Bool :=
  forceState (rowState i) fun s =>
  forceStates ((children i).map rowState) fun hs =>
  ((children i).all (fun j => Nat.blt j i) && Nat.ble (rowFuel i) 32) &&
    S17BoolCompute.runHB 0 (hole hs) (rowFuel i) s.rts s.c s.L s.n s.d s.seen

theorem rowCheckB_eq (i : ℕ) : rowCheckB i = rowCheck i := by
  simp only [rowCheckB, rowCheck, S17BoolCompute.runHB_eq_runH]

end Seed17H2Data

namespace Seed17H2Cert
open Seed17Search Seed17H2Data

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
theorem check0 : ∀ i : ℕ, i < 28 → rowCheck (0+i) = true := by
  intro i hi
  rw [← rowCheckB_eq]
  interval_cases i <;> decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
theorem check28 : ∀ i : ℕ, i < 28 → rowCheck (28+i) = true := by
  intro i hi
  rw [← rowCheckB_eq]
  interval_cases i <;> decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
theorem check56 : ∀ i : ℕ, i < 28 → rowCheck (56+i) = true := by
  intro i hi
  rw [← rowCheckB_eq]
  interval_cases i <;> decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
theorem check84 : ∀ i : ℕ, i < 28 → rowCheck (84+i) = true := by
  intro i hi
  rw [← rowCheckB_eq]
  interval_cases i <;> decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
theorem check112 : ∀ i : ℕ, i < 28 → rowCheck (112+i) = true := by
  intro i hi
  rw [← rowCheckB_eq]
  interval_cases i <;> decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
theorem check140 : ∀ i : ℕ, i < 28 → rowCheck (140+i) = true := by
  intro i hi
  rw [← rowCheckB_eq]
  interval_cases i <;> decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
theorem check168 : ∀ i : ℕ, i < 28 → rowCheck (168+i) = true := by
  intro i hi
  rw [← rowCheckB_eq]
  interval_cases i <;> decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
theorem check196 : ∀ i : ℕ, i < 28 → rowCheck (196+i) = true := by
  intro i hi
  rw [← rowCheckB_eq]
  interval_cases i <;> decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
theorem check224 : ∀ i : ℕ, i < 28 → rowCheck (224+i) = true := by
  intro i hi
  rw [← rowCheckB_eq]
  interval_cases i <;> decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
theorem check252 : ∀ i : ℕ, i < 28 → rowCheck (252+i) = true := by
  intro i hi
  rw [← rowCheckB_eq]
  interval_cases i <;> decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
theorem check280 : ∀ i : ℕ, i < 28 → rowCheck (280+i) = true := by
  intro i hi
  rw [← rowCheckB_eq]
  interval_cases i <;> decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
theorem check308 : ∀ i : ℕ, i < 28 → rowCheck (308+i) = true := by
  intro i hi
  rw [← rowCheckB_eq]
  interval_cases i <;> decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
theorem check336 : ∀ i : ℕ, i < 28 → rowCheck (336+i) = true := by
  intro i hi
  rw [← rowCheckB_eq]
  interval_cases i <;> decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
theorem check364 : ∀ i : ℕ, i < 28 → rowCheck (364+i) = true := by
  intro i hi
  rw [← rowCheckB_eq]
  interval_cases i <;> decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8000 in
theorem check392 : ∀ i : ℕ, i < 13 → rowCheck (392+i) = true := by
  intro i hi
  rw [← rowCheckB_eq]
  interval_cases i <;> decide +kernel

theorem rows_checked : ∀ i : ℕ, i < 405 → rowCheck i = true := by
  intro i hi
  by_cases h0 : i < 28
  · have he : 0+(i-0) = i := by omega
    exact Eq.mp (congrArg (fun j => rowCheck j = true) he) (check0 (i-0) (by omega))
  by_cases h28 : i < 56
  · have he : 28+(i-28) = i := by omega
    exact Eq.mp (congrArg (fun j => rowCheck j = true) he) (check28 (i-28) (by omega))
  by_cases h56 : i < 84
  · have he : 56+(i-56) = i := by omega
    exact Eq.mp (congrArg (fun j => rowCheck j = true) he) (check56 (i-56) (by omega))
  by_cases h84 : i < 112
  · have he : 84+(i-84) = i := by omega
    exact Eq.mp (congrArg (fun j => rowCheck j = true) he) (check84 (i-84) (by omega))
  by_cases h112 : i < 140
  · have he : 112+(i-112) = i := by omega
    exact Eq.mp (congrArg (fun j => rowCheck j = true) he) (check112 (i-112) (by omega))
  by_cases h140 : i < 168
  · have he : 140+(i-140) = i := by omega
    exact Eq.mp (congrArg (fun j => rowCheck j = true) he) (check140 (i-140) (by omega))
  by_cases h168 : i < 196
  · have he : 168+(i-168) = i := by omega
    exact Eq.mp (congrArg (fun j => rowCheck j = true) he) (check168 (i-168) (by omega))
  by_cases h196 : i < 224
  · have he : 196+(i-196) = i := by omega
    exact Eq.mp (congrArg (fun j => rowCheck j = true) he) (check196 (i-196) (by omega))
  by_cases h224 : i < 252
  · have he : 224+(i-224) = i := by omega
    exact Eq.mp (congrArg (fun j => rowCheck j = true) he) (check224 (i-224) (by omega))
  by_cases h252 : i < 280
  · have he : 252+(i-252) = i := by omega
    exact Eq.mp (congrArg (fun j => rowCheck j = true) he) (check252 (i-252) (by omega))
  by_cases h280 : i < 308
  · have he : 280+(i-280) = i := by omega
    exact Eq.mp (congrArg (fun j => rowCheck j = true) he) (check280 (i-280) (by omega))
  by_cases h308 : i < 336
  · have he : 308+(i-308) = i := by omega
    exact Eq.mp (congrArg (fun j => rowCheck j = true) he) (check308 (i-308) (by omega))
  by_cases h336 : i < 364
  · have he : 336+(i-336) = i := by omega
    exact Eq.mp (congrArg (fun j => rowCheck j = true) he) (check336 (i-336) (by omega))
  by_cases h364 : i < 392
  · have he : 364+(i-364) = i := by omega
    exact Eq.mp (congrArg (fun j => rowCheck j = true) he) (check364 (i-364) (by omega))
  have he : 392+(i-392) = i := by omega
  exact Eq.mp (congrArg (fun j => rowCheck j = true) he) (check392 (i-392) (by omega))

theorem rows_sound : ∀ i : ℕ, i < 405 →
    S17ChunkCore.walk (oneStep 0) ((i+1)*32) (rowState i) = true := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi
    have hc := rows_checked i hi
    simp only [rowCheck, forceState_eq, forceStates_eq, Bool.and_eq_true] at hc
    have hh : ∀ s ∈ (children i).map rowState,
        S17ChunkCore.walk (oneStep 0) (i*32) s = true := by
      intro s hs
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hs
      have hjlt : j < i := by
        have ht := List.all_eq_true.mp hc.1.1 j hj
        simpa only [Nat.blt_eq] using ht
      exact S17ChunkCore.walk_mono (oneStep 0) (by omega)
        (ih j hjlt (lt_trans hjlt hi))
    have hhcheck : S17ChunkCore.cut (oneStep 0) (hole ((children i).map rowState))
        (rowFuel i) (rowState i) = true := by
      rw [cut_eq_runH]
      exact hc.2
    have hdone := cut_extend_list (oneStep 0) ((children i).map rowState) (i*32) hh
      (rowFuel i) (rowState i) hhcheck
    have hfu := Nat.le_of_ble_eq_true hc.1.2
    exact S17ChunkCore.walk_mono (oneStep 0) (by omega) hdone

set_option maxRecDepth 8000 in
theorem h2_root_run : run 0 12960 [19,13,11] 1 20 161280 95095 true = true := by
  have h := rows_sound 404 (by decide)
  have hs : rowState 404 = ⟨[19,13,11],1,20,161280,95095,true⟩ := by
    apply (eqState_iff _ _).mp
    decide +kernel
  have hf : (404+1)*32 = 12960 := by decide
  rw [hs, hf, walk_eq_runState] at h
  simpa only [runState] using h

end Seed17H2Cert

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R3_H3_R1_H4_R1_H3_R1_H1_R1.H2 := by
  intro U _ allowed known hdvd hi lo
  exact Seed17Search.h2_window_impossible allowed known hdvd hi lo Seed17H2Cert.h2_root_run
