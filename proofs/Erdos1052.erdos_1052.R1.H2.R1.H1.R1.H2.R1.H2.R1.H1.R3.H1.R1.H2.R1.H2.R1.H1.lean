import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R3_H1_R1_H2_R1_H2_R1
import Mathlib

/-! A finite sieve for the prime multipliers of the binary exponent.
A divisor and its complementary factor with residue two modulo three
force two contributions to the simple prime three. The other certificates
follow prime divisors of successive increments until a square occurs. -/
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts exists_prime_mod3)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (setup hK54 kill_sq mod_of_dvd_two_mod_four)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1 (tpd)

private def sourceAt (k : ℕ) := 2^(2*k) + 1

private structure SieveRules (s : ℕ) (P : Finset ℕ) : Prop where
  binary (r : ℕ) : r.Prime → r ≠ 2 → r ≠ 5 → r ∣ s → r ∈ P
  fixedSeed : 313 ∈ P
  successor {v : ℕ} (r : ℕ) : r.Prime → r ≠ 2 → r ≠ 5 → v ∈ P → r ∣ v+1 → r ∈ P
  oneDonor {r t : ℕ} : r ∈ P → t ∈ P → 3 ∣ r+1 → 3 ∣ t+1 → r=t
  noSquare (r : ℕ) : r.Prime → r ≠ 2 → r ≠ 5 → ∀ F : Finset ℕ, F ⊆ P →
    r*r ∣ s * (1 + 5^4) * ∏ v ∈ F, (v+1) → False

private def firstPart (k code : ℕ) : ℕ :=
  let u := 2^k + 1
  let v := 2^((k+1)/2)
  let z := if code = 0 then u - v else if code = 1 then u + v else code
  if 5 ∣ z then z/5 else z

private def splitsAt (k code : ℕ) : Bool :=
  let x := firstPart k code
  let y := sourceAt k / 5 / x
  decide (x%3 = 2 ∧ y%3 = 2 ∧ ¬2 ∣ x ∧ ¬2 ∣ y ∧ ¬5 ∣ x ∧ ¬5 ∣ y ∧ x*y ∣ sourceAt k)

private theorem separated {k code : ℕ} {P : Finset ℕ} (rules : SieveRules (sourceAt k) P)
    (split : splitsAt k code = true) : False := by
  let x := firstPart k code
  let y := sourceAt k / 5 / x
  change decide (x%3 = 2 ∧ y%3 = 2 ∧ ¬2 ∣ x ∧ ¬2 ∣ y ∧ ¬5 ∣ x ∧ ¬5 ∣ y ∧ x*y ∣ sourceAt k) = true at split
  obtain ⟨mx,my,xOdd,yOdd,xFive,yFive,divides⟩ := of_decide_eq_true split
  obtain ⟨r,pr,rx,mr⟩ := exists_prime_mod3 x mx
  obtain ⟨t,pt,ty,mt⟩ := exists_prime_mod3 y my
  have hr2 : r ≠ 2 := fun e => xOdd (e ▸ rx)
  have ht2 : t ≠ 2 := fun e => yOdd (e ▸ ty)
  have hr5 : r ≠ 5 := fun e => xFive (e ▸ rx)
  have ht5 : t ≠ 5 := fun e => yFive (e ▸ ty)
  have pair := (Nat.mul_dvd_mul rx ty).trans divides
  have rmem := rules.binary r pr hr2 hr5 ((dvd_mul_right r t).trans pair)
  have tmem := rules.binary t pt ht2 ht5 ((dvd_mul_left t r).trans pair)
  have same := rules.oneDonor rmem tmem (by omega) (by omega)
  subst t
  apply rules.noSquare r pr hr2 hr5 ∅ (Finset.empty_subset _)
  simp only [Finset.prod_empty, mul_one]
  exact Nat.dvd_trans pair (Nat.dvd_mul_right _ _)

private structure ChainData where
  index : ℕ
  nodes : List ℕ
  clash : ℕ

private def linked (s p : ℕ) (prior : List ℕ) : Bool :=
  decide ((2 ≤ p ∧ p.minFac = p) ∧ p ≠ 2 ∧ p ≠ 5) &&
    (decide (p ∣ s) || decide (p = 313) || prior.any (fun v => decide (p ∣ v+1)))

private def walkChain (s : ℕ) : List ℕ → List ℕ → Bool
  | _, [] => true
  | past, r :: tail => linked s r past && walkChain s (r::past) tail

private theorem walkSound {s : ℕ} {P : Finset ℕ} (rules : SieveRules s P)
    (past future : List ℕ) (ready : ∀ v ∈ past, v ∈ P) (ok : walkChain s past future = true) :
    ∀ v ∈ future, v ∈ P := by
  induction future generalizing past with
  | nil => simp
  | cons r tail ih =>
    obtain ⟨step,rest⟩ := Bool.and_eq_true_iff.mp ok
    simp only [linked, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true] at step
    obtain ⟨⟨test,h2,h5⟩, cases⟩ := step
    have pr := Nat.prime_def_minFac.mpr test
    have present : r ∈ P := by
      rcases cases with (root | fixed) | ⟨v,hv,edge⟩
      · exact rules.binary r pr h2 h5 root
      · exact fixed ▸ rules.fixedSeed
      · exact rules.successor r pr h2 h5 (ready v hv) edge
    intro v member
    rcases List.mem_cons.mp member with eqn | later
    · exact eqn ▸ present
    · exact ih (r::past) (fun t membership => (List.mem_cons.mp membership).elim
        (fun eqn => eqn ▸ present) (ready t)) rest v later

private def chainCheck (c : ChainData) : Bool :=
  walkChain (sourceAt c.index) [] c.nodes &&
    decide (c.clash.Prime ∧ c.clash ≠ 2 ∧ c.clash ≠ 5 ∧
      c.clash*c.clash ∣ sourceAt c.index * (1 + 5^4) * ∏ v ∈ c.nodes.toFinset, (v+1))

private theorem chainImpossible {c : ChainData} {P : Finset ℕ} (rules : SieveRules (sourceAt c.index) P)
    (ok : chainCheck c = true) : False := by
  obtain ⟨path,cert⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨pr,oddR,notFive,duplicated⟩ := of_decide_eq_true cert
  exact rules.noSquare c.clash pr oddR notFive c.nodes.toFinset
    (fun v hv => walkSound rules [] c.nodes (by simp) path v (List.mem_toFinset.mp hv)) duplicated

private def pairs : List (ℕ × ℕ) :=
  [(5237,41897), (5281,211241), (5297,2966321), (5309,361013), (5347,149717),
    (5351,107021), (5387,107741), (5407,1), (5417,3553553), (5431,1194821),
    (5443,21773), (5449,610289), (5477,0), (5483,109661), (5501,0),
    (5503,22013), (5507,18415409), (5527,22109), (5531,44249), (5557,22229),
    (5563,89009), (5569,22277), (5573,8671589), (5581,491129), (5591,44729),
    (5639,1), (5651,3232373), (5653,22613), (5657,19052777), (5659,22637),
    (5669,385493), (5693,318809), (5701,159629), (5711,1), (5717,0),
    (5743,22973), (5749,229961), (5779,23117), (5783,31135673), (5791,92657),
    (5807,46457), (5821,791657), (5839,23357), (5843,20871197), (5849,608297),
    (5857,163997), (5861,8768057), (5869,0), (5879,1), (5881,1152677),
    (5923,379073), (5927,47417), (5953,23813), (6007,24029), (6029,265277),
    (6037,0), (6047,1), (6053,5423489), (6073,97169), (6079,24317),
    (6089,7501649), (6101,48809), (6113,1956161), (6121,905909), (6131,1152629),
    (6133,24533), (6143,6241289), (6151,1), (6197,347033), (6229,24917),
    (6247,24989), (6257,125141), (6271,3110417), (6277,175757), (6317,126341),
    (6329,1949333), (6337,25349), (6343,25373), (6359,50873), (6367,25469),
    (6379,178613), (6389,8637929), (6427,6272753), (6449,1986293), (6451,490277),
    (6473,129461), (6481,648101), (6491,51929), (6521,599933), (6547,26189),
    (6571,34405757), (6577,26309), (6599,527921), (6607,1), (6637,59839193),
    (6653,0), (6661,1465421), (6673,26693), (6679,26717), (6701,53609),
    (6703,26813), (6709,0), (6763,5139881), (6793,1086881), (6823,109169),
    (6827,54617), (6829,24447821), (6833,1940573), (6863,713753), (6869,126004937),
    (6883,110129), (6899,634709), (6911,21120017), (6917,0), (6947,3473501),
    (6977,55817), (6983,139661), (6991,782993), (6997,0), (7001,56009),
    (7027,28109), (7043,394409), (7057,28229), (7069,28277), (7079,481373),
    (7109,56873), (7127,1), (7129,28517), (7151,1), (7159,1),
    (7177,114833), (7187,919937), (7207,119376749), (7213,548189), (7237,28949),
    (7247,57977), (7283,1893581), (7297,554573), (7331,2785781), (7333,29333),
    (7351,1), (7369,1798037), (7393,29573)]

private def chains : List ChainData :=
  [⟨5209,[125017,17],3⟩,
    ⟨5233,[313981,4243,1061],3⟩,
    ⟨5273,[49355281,368323],11⟩,
    ⟨5441,[12144313,13],7⟩,
    ⟨5521,[530017,6163,67,17],3⟩,
    ⟨5683,[313,157,12752653],79⟩,
    ⟨5737,[481909,337],13⟩,
    ⟨5851,[351061,683],3⟩,
    ⟨5897,[141529,14153,337],13⟩,
    ⟨6043,[41189089,179083,44771,13],7⟩,
    ⟨6091,[7163017,17],3⟩,
    ⟨6203,[39078901,47,947],3⟩,
    ⟨6361,[305329,1607,67,17],3⟩,
    ⟨6761,[24582997,11,23],3⟩,
    ⟨6803,[13061761,932983,13],7⟩,
    ⟨6841,[820921,410461,13,15787,3947],7⟩,
    ⟨6857,[411421,18701],3⟩,
    ⟨7121,[17175853,107],3⟩,
    ⟨7193,[172633,11,59],3⟩,
    ⟨7307,[313,350737],157⟩]

private def exceptions : List ℕ := [5227, 5323, 5939, 7211, 7243, 7321]

set_option maxRecDepth 160000 in
set_option maxHeartbeats 4000000 in
private theorem goodPairs : pairs.all (fun d => splitsAt d.1 d.2) = true := by decide +kernel

set_option maxRecDepth 160000 in
set_option maxHeartbeats 4000000 in
private theorem goodChains : chains.all chainCheck = true := by decide +kernel

private def multipliers : List ℕ :=
  [5209, 5227, 5233, 5237, 5273, 5281, 5297, 5309, 5323, 5347, 5351, 5387, 5407,
    5417, 5431, 5441, 5443, 5449, 5477, 5483, 5501, 5503, 5507, 5521, 5527, 5531,
    5557, 5563, 5569, 5573, 5581, 5591, 5639, 5651, 5653, 5657, 5659, 5669, 5683,
    5693, 5701, 5711, 5717, 5737, 5743, 5749, 5779, 5783, 5791, 5807, 5821, 5839,
    5843, 5849, 5851, 5857, 5861, 5869, 5879, 5881, 5897, 5923, 5927, 5939, 5953,
    6007, 6029, 6037, 6043, 6047, 6053, 6073, 6079, 6089, 6091, 6101, 6113, 6121,
    6131, 6133, 6143, 6151, 6197, 6203, 6229, 6247, 6257, 6271, 6277, 6317, 6329,
    6337, 6343, 6359, 6361, 6367, 6379, 6389, 6427, 6449, 6451, 6473, 6481, 6491,
    6521, 6547, 6571, 6577, 6599, 6607, 6637, 6653, 6661, 6673, 6679, 6701, 6703,
    6709, 6761, 6763, 6793, 6803, 6823, 6827, 6829, 6833, 6841, 6857, 6863, 6869,
    6883, 6899, 6911, 6917, 6947, 6977, 6983, 6991, 6997, 7001, 7027, 7043, 7057,
    7069, 7079, 7109, 7121, 7127, 7129, 7151, 7159, 7177, 7187, 7193, 7207, 7211,
    7213, 7237, 7243, 7247, 7283, 7297, 7307, 7321, 7331, 7333, 7351, 7369, 7393]

private theorem covered : multipliers.all (fun q => (pairs.any (fun p => p.1 == q) || chains.any (fun c => c.index == q)) || exceptions.contains q) = true := by decide +kernel

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (two_mul_le path_bound tail_bound exists_child)

private def BalanceAt (S : Finset ℕ) (u t : ℕ) : Prop :=
  u * (∏ p ∈ S, (p+1)) = t * ∏ p ∈ S, p

private lemma reverseStep {p w t : ℕ} {S : Finset ℕ} (hn : p ∉ S)
    (h : BalanceAt S (w*(p+1)) t) : BalanceAt (insert p S) (p*w) t := by
  unfold BalanceAt at *
  simp only [Finset.prod_insert hn]
  calc
    p*w*((p+1)* ∏ x ∈ S, (x+1)) = p*((w*(p+1))* ∏ x ∈ S, (x+1)) := by ring
    _ = t * (p * ∏ x ∈ S, x) := by rw [h]; ring

private lemma advanceStep {p w v t : ℕ} {S : Finset ℕ} (hn : p ∉ S) (hp : 0<p)
    (h : BalanceAt (insert p S) (p*w*v) t) : BalanceAt S (w*(p+1)*v) t := by
  unfold BalanceAt at *
  simp only [Finset.prod_insert hn] at h
  apply Nat.eq_of_mul_eq_mul_left hp
  calc
    p * ((w*(p+1)*v)* ∏ x ∈ S, (x+1)) = p*w*v*((p+1)* ∏ x ∈ S, (x+1)) := by ring
    _ = p * (t * ∏ x ∈ S, x) := by rw [h]; ring

private lemma splitBalanceAt (P : Finset ℕ) (hs : ∀ x ∈ P, x.Prime ∧ x ≠ 2)
    (u v t : ℕ) (bal : BalanceAt P (u*v) t) :
    ∃ L R : Finset ℕ, ∃ a b : ℕ, Disjoint L R ∧ L ∪ R = P ∧ a*b=t ∧ BalanceAt L u a ∧ BalanceAt R v b := by
  induction P using Finset.induction_on_max generalizing u v t with
  | empty =>
    exact ⟨∅, ∅, u, v, by simp, by simp, by simpa [BalanceAt] using bal, by simp [BalanceAt], by simp [BalanceAt]⟩
  | insert p S lt ih =>
    have hn : p ∉ S := fun h => (lt p h).false
    have hS : ∀ x ∈ S, x.Prime ∧ x ≠ 2 := fun x hx => hs x (Finset.mem_insert_of_mem hx)
    obtain ⟨prime, oddp⟩ := hs p (Finset.mem_insert_self ..)
    have seed : p ∣ u*v := by
      have d : p ∣ (u*v)*(∏ x ∈ insert p S, (x+1)) := by
        rw [bal, Finset.prod_insert hn]
        exact (Nat.dvd_mul_right _ _).trans (Nat.dvd_mul_left _ _)
      rcases prime.dvd_mul.mp d with d | d
      · exact d
      · obtain ⟨x,hx,dx⟩ := (Prime.dvd_finsetProd_iff prime.prime _).mp d
        have h := two_mul_le prime oddp (hs x hx).1 (hs x hx).2 dx
        rcases Finset.mem_insert.mp hx with rfl | h'
        · have := prime.two_le; omega
        · have := lt x h'; omega
    rcases prime.dvd_mul.mp seed with ⟨w,rfl⟩ | ⟨w,rfl⟩
    · obtain ⟨L,R,a,b,dis,un,ab,fl,fr⟩ := ih hS _ _ _ (advanceStep hn prime.pos bal)
      have nR : p ∉ R := fun h => hn (un ▸ Finset.mem_union_right L h)
      have nL : p ∉ L := fun h => hn (un ▸ Finset.mem_union_left R h)
      exact ⟨insert p L,R,a,b, Finset.disjoint_insert_left.mpr ⟨nR,dis⟩,
        by rw [Finset.insert_union,un], ab, reverseStep nL fl, fr⟩
    · rw [Nat.mul_comm u] at bal
      obtain ⟨R,L,b,a,dis,un,ab,fr,fl⟩ := ih hS _ _ _ (advanceStep hn prime.pos bal)
      have nR : p ∉ R := fun h => hn (un ▸ Finset.mem_union_left L h)
      have nL : p ∉ L := fun h => hn (un ▸ Finset.mem_union_right R h)
      exact ⟨L,insert p R,a,b, Finset.disjoint_insert_right.mpr ⟨nL,dis.symm⟩,
        by rw [Finset.union_comm,Finset.insert_union,un], by rwa [mul_comm], fl, reverseStep nR fr⟩

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (two_mul_le path_bound tail_bound exists_child B_step B_anti one_add_le_B two_pow_of_no_odd_prime)

private def gain (S : Finset ℕ) : ℚ := ∏ x ∈ S, (1+1/(x : ℚ))
private def ramp (x : ℕ) : ℚ := ((x : ℚ)+1)/((x : ℚ)-1)

private structure PureSupport (S : Finset ℕ) : Prop where
  oddPrime {p} : p ∈ S → p.Prime ∧ p ≠ 2
  closed {p r} : p ∈ S → r.Prime → r ≠ 2 → r ∣ p+1 → r ∈ S
  unique {p q r} : p ∈ S → q ∈ S → r.Prime → r ≠ 2 → r ∣ p+1 → r ∣ q+1 → p=q
  square {p r} : p ∈ S → r.Prime → r ≠ 2 → ¬r*r ∣ p+1

private lemma forestTail {S F : Finset ℕ} (hS : PureSupport S) (M B : ℕ) (m4 : 4 ≤ M)
    (b4 : 4 ≤ B) (floor : ∀ p ∈ S \ F, B ≤ p)
    (terminal : ∀ p ∈ S \ F, (∃ j : ℕ, p+1=2^j) → M ≤ p) :
    gain (S \ F) ≤ ramp B ^ F.card * (((M : ℚ)+1)/((M : ℚ)-3)) := by
  classical
  let T := S \ F
  obtain ⟨g, hg⟩ := exists_child (∅ : Finset ℕ)
  have orig {p} (hp : p ∈ T) : p ∈ S := (Finset.mem_sdiff.mp hp).1
  have gz {p} (h : g p ≠ 1) := (hg p).2.2.1 h
  have sep {p} (h : p ∈ T) (u : g p ≠ 1) : 2*g p ≤ p+1 :=
    two_mul_le (gz u).1 (gz u).2.1 (hS.oddPrime (orig h)).1 (hS.oddPrime (orig h)).2 (hg p).1
  have ng {p} (h : g p ∈ T) : g p ≠ 1 := (hS.oddPrime (orig h)).1.ne_one
  have same {p q} (h : p ∈ T) (i : q ∈ T) (a : g p ≠ 1) (e : g p = g q) : p=q :=
    hS.unique (orig h) (orig i) (gz a).1 (gz a).2.1 (hg p).1 (e ▸ (hg q).1)
  let L := T.filter fun p => g p ∉ T
  let C := L.filter fun p => g p ≠ 1
  let E := L.filter fun p => g p = 1
  have chain : gain T ≤ ∏ p ∈ L, ramp p := by
    apply path_bound g ramp _ T rfl
    · exact fun p hp => (hS.oddPrime (orig hp)).1.pos
    · intro p hp hgp
      have := sep hp (ng hgp)
      have := (hS.oddPrime (orig hgp)).1.two_le
      omega
    · exact fun p hp q hq hgp he => same hp hq (ng hgp) he
    · exact fun p hp => one_add_le_B (hS.oddPrime (orig hp)).1.two_le
    · exact fun p hp hgp => B_step (hS.oddPrime (orig hgp)).1.two_le (sep hp (ng hgp))
  have sub {p} (hp : p ∈ L) : p ∈ T := (Finset.mem_filter.mp hp).1
  have count : C.card ≤ F.card := by
    apply Finset.card_le_card_of_injOn g
    · intro p hp
      obtain ⟨hL,hn⟩ := Finset.mem_filter.mp hp
      have h := hS.closed (orig (sub hL)) (gz hn).1 (gz hn).2.1 (hg p).1
      by_contra hf
      exact (Finset.mem_filter.mp hL).2 (Finset.mem_sdiff.mpr ⟨h,hf⟩)
    · intro p hp q hq he
      exact same (sub (Finset.mem_filter.mp hp).1) (sub (Finset.mem_filter.mp hq).1)
        (Finset.mem_filter.mp hp).2 he
  have dyad {p} (hp : p ∈ E) : ∃ j : ℕ, p+1=2^j := by
    apply two_pow_of_no_odd_prime
    intro r hr hn hd
    exact Finset.notMem_empty _ ((hg p).2.1 (Finset.mem_filter.mp hp).2 r hr hn hd)
  have ends := tail_bound E.card E M rfl m4
    (fun p hp => terminal p (sub (Finset.mem_filter.mp hp).1) (dyad hp))
    (by
      intro p hp q hq hlt
      obtain ⟨i,hi⟩ := dyad hp
      obtain ⟨j,hj⟩ := dyad hq
      have hjj : i<j := by
        by_contra! h
        have := Nat.pow_le_pow_right (by decide : 0<2) h
        omega
      have := Nat.pow_le_pow_right (by decide : 0<2) (show i+1≤j by omega)
      rw [pow_succ] at this
      omega)
  have Bq : (4 : ℚ) ≤ B := by exact_mod_cast b4
  have br : 1 ≤ ramp B := by unfold ramp; rw [le_div_iff₀ (by linarith)]; linarith
  have rest : (∏ p ∈ C, ramp p) ≤ ramp B ^ F.card := by
    calc
      _ ≤ ∏ _p ∈ C, ramp B := by
        apply Finset.prod_le_prod
        · intro p hp
          have hx := (hS.oddPrime (orig (sub (Finset.mem_filter.mp hp).1))).1.two_le
          have hq : (2 : ℚ) ≤ p := by exact_mod_cast hx
          unfold ramp
          exact div_nonneg (by linarith) (by linarith)
        · exact fun p hp => B_anti (by omega) (floor p (sub (Finset.mem_filter.mp hp).1))
      _ = _ := by simp
      _ ≤ _ := pow_le_pow_right₀ br count
  have parts : (∏ p ∈ L, ramp p) = (∏ p ∈ C, ramp p)*(∏ p ∈ E, ramp p) := by
    simpa [C,E] using (Finset.prod_filter_mul_prod_filter_not L (fun p => g p ≠ 1) ramp).symm
  have nonneg : 0 ≤ ∏ p ∈ E, ramp p := by
    apply Finset.prod_nonneg
    intro p hp
    have hx := (hS.oddPrime (orig (sub (Finset.mem_filter.mp hp).1))).1.two_le
    have hq : (2 : ℚ) ≤ p := by exact_mod_cast hx
    exact div_nonneg (by linarith) (by linarith)
  exact chain.trans (parts.le.trans (mul_le_mul rest ends nonneg (pow_nonneg (by linarith) _)))
private def smallPrimes : List ℕ := [7, 13, 31, 61, 103, 127, 223, 433, 487, 823, 853, 991, 1663, 1777, 1783, 1951, 3301, 3463, 3583, 3967]

private def blockAt : Fin 16 → List ℕ := ![
  [0, 0, 3, 0, 3, 3, 0, 3, 3, 5, 3, 3, 5, 3, 3, 0, 3, 5, 19, 3, 3, 11, 3, 3, 7, 3, 3, 5, 3, 3, 0, 3, 5,
   17, 3, 3, 37, 3, 7, 5, 3, 3, 5, 3, 3, 7, 3, 5, 7, 3, 3, 0, 3, 3, 5, 3, 3, 5, 3, 7, 11, 3, 5, 0, 3,
   3, 7, 3, 3, 5, 3, 11, 5, 3, 3, 19, 3, 5, 79, 3, 7, 41, 3, 3, 13, 3, 3, 5, 3, 3, 53255, 3, 5, 11, 3,
   3, 97, 3, 3, 5, 3, 7, 5, 3, 11, 53, 3, 5, 7, 3, 13, 0, 3, 3, 5, 3, 3, 5, 3, 3, 11, 3, 5, 13, 3, 3,
   11, 3],
  [3, 7, 3, 3, 5, 3, 3, 17, 3, 5, 139, 3, 3, 71, 3, 7, 17, 3, 3, 5, 3, 13, 7, 3, 5, 11, 3, 3, 157, 3,
   3, 11, 3, 17, 5, 3, 7, 83, 3, 5, 13, 3, 11, 7, 3, 3, 5, 3, 3, 5, 3, 3, 19, 3, 5, 23, 3, 7, 11, 3,
   13, 5, 3, 3, 5, 3, 3, 17, 3, 5, 199, 3, 3, 13, 3, 11, 5, 3, 7, 5, 3, 3, 211, 3, 5, 7, 3, 3, 0, 3,
   19, 5, 3, 3, 5, 3, 3, 11, 3, 5, 229, 3, 3, 29, 3, 3, 7, 3, 11, 5, 3, 3, 13, 3, 5, 0, 3, 3, 17, 3, 7,
   5, 3, 3, 5, 3, 3, 7],
  [3, 5, 11, 3, 3, 131, 3, 17, 23, 3, 13, 5, 3, 7, 271, 3, 5, 137, 3, 19, 7, 3, 3, 13, 3, 3, 5, 3, 3,
   11, 3, 5, 17, 3, 7, 11, 3, 3, 19, 3, 3, 5, 3, 3, 43, 3, 5, 19, 3, 13, 307, 3, 3, 5, 3, 7, 5, 3, 17,
   79, 3, 5, 7, 3, 3, 23, 3, 3, 11, 3, 3, 5, 3, 3, 331, 3, 5, 23, 3, 11, 337, 3, 3, 7, 3, 3, 5, 3, 13,
   173, 3, 5, 17, 3, 3, 19, 3, 7, 5, 3, 23, 5, 3, 3, 7, 3, 5, 53255, 3, 17, 367, 3, 11, 5, 3, 3, 5, 3,
   7, 47, 3, 5, 379, 3, 3, 7, 3, 13],
  [5, 3, 3, 5, 3, 19, 11, 3, 5, 197, 3, 7, 13, 3, 3, 17, 3, 11, 5, 3, 3, 29, 3, 5, 19, 3, 3, 0, 3, 3,
   5, 3, 7, 5, 3, 3, 29, 3, 5, 7, 3, 23, 0, 3, 3, 5, 3, 3, 5, 3, 11, 13, 3, 5, 439, 3, 3, 17, 3, 3, 7,
   3, 19, 5, 3, 29, 17, 3, 5, 227, 3, 3, 11, 3, 7, 5, 3, 13, 5, 3, 3, 7, 3, 5, 67, 3, 3, 23, 3, 3, 13,
   3, 3, 5, 3, 7, 31, 3, 5, 11, 3, 3, 7, 3, 3, 11, 3, 3, 5, 3, 23, 0, 3, 5, 499, 3, 7, 17, 3, 19, 5, 3,
   3, 5, 3, 3, 73, 3],
  [5, 13, 3, 3, 11, 3, 17, 5, 3, 7, 5, 3, 3, 263, 3, 5, 7, 3, 3, 19, 3, 11, 5, 3, 29, 5, 3, 13, 23, 3,
   5, 17, 3, 3, 547, 3, 3, 7, 3, 3, 5, 3, 3, 11, 3, 5, 43, 3, 19, 281, 3, 7, 5, 3, 11, 5, 3, 17, 7, 3,
   5, 31, 3, 3, 577, 3, 13, 19, 3, 3, 5, 3, 7, 293, 3, 5, 11, 3, 3, 7, 3, 3, 29, 3, 3, 5, 3, 11, 601,
   3, 5, 17, 3, 7, 607, 3, 3, 23, 3, 3, 5, 3, 3, 11, 3, 5, 619, 3, 17, 11, 3, 29, 5, 3, 7, 5, 3, 3, 13,
   3, 5, 7, 3, 31, 19, 3, 3, 5],
  [3, 3, 5, 3, 3, 17, 3, 5, 11, 3, 3, 163, 3, 3, 7, 3, 13, 5, 3, 3, 661, 3, 5, 83, 3, 11, 31, 3, 7, 13,
   3, 17, 5, 3, 19, 7, 3, 5, 23, 3, 3, 29, 3, 3, 37, 3, 3, 5, 3, 7, 691, 3, 5, 19, 3, 13, 7, 3, 11, 5,
   3, 23, 5, 3, 3, 17, 3, 5, 13, 3, 7, 89, 3, 3, 5, 3, 3, 5, 3, 3, 11, 3, 5, 181, 3, 3, 727, 3, 31, 5,
   3, 7, 5, 3, 13, 23, 3, 5, 7, 3, 3, 53, 3, 3, 5, 3, 3, 5, 3, 3, 19, 3, 5, 11, 3, 3, 17, 3, 37, 7, 3,
   3, 5, 3, 11, 383, 3, 5],
  [29, 3, 23, 193, 3, 7, 5, 3, 3, 5, 3, 3, 7, 3, 5, 7, 3, 3, 11, 3, 19, 5, 3, 3, 5, 3, 7, 37, 3, 5, 17,
   3, 3, 7, 3, 3, 5, 3, 3, 5, 3, 3, 811, 3, 5, 11, 3, 7, 23, 3, 3, 11, 3, 31, 5, 3, 17, 13, 3, 5, 829,
   3, 11, 0, 3, 3, 5, 3, 7, 5, 3, 23, 41, 3, 5, 7, 3, 19, 11, 3, 3, 5, 3, 13, 5, 3, 3, 29, 3, 5, 17, 3,
   3, 431, 3, 11, 7, 3, 3, 5, 3, 37, 67, 3, 5, 19, 3, 17, 877, 3, 7, 5, 3, 41, 5, 3, 29, 7, 3, 5, 0, 3,
   13, 0, 3, 3, 5, 3],
  [11, 5, 3, 7, 17, 3, 5, 13, 3, 3, 7, 3, 23, 17, 3, 3, 5, 3, 31, 229, 3, 5, 11, 3, 7, 19, 3, 3, 43, 3,
   17, 5, 3, 11, 7, 3, 5, 467, 3, 3, 937, 3, 3, 5, 3, 7, 5, 3, 3, 31, 3, 5, 7, 3, 3, 11, 3, 3, 23, 3,
   3, 5, 3, 19, 17, 3, 5, 41, 3, 3, 967, 3, 13, 7, 3, 29, 5, 3, 3, 0, 3, 5, 19, 3, 37, 13, 3, 7, 11, 3,
   3, 5, 3, 3, 7, 3, 5, 71, 3, 11, 997, 3, 3, 5, 3, 3, 5, 3, 7, 503, 3, 5, 1009, 3, 43, 7, 3, 3, 5, 3,
   19, 5, 3, 3, 13, 3, 5, 23],
  [3, 7, 79, 3, 11, 29, 3, 3, 5, 3, 3, 19, 3, 5, 31, 3, 3, 521, 3, 3, 5, 3, 7, 5, 3, 3, 11, 3, 5, 7, 3,
   3, 151, 3, 29, 13, 3, 11, 5, 3, 3, 41, 3, 5, 1069, 3, 3, 67, 3, 19, 7, 3, 3, 5, 3, 17, 23, 3, 5, 11,
   3, 13, 41, 3, 7, 5, 3, 37, 5, 3, 11, 7, 3, 5, 13, 3, 31, 19, 3, 3, 47, 3, 3, 5, 3, 7, 11, 3, 5, 17,
   3, 23, 7, 3, 3, 5, 3, 3, 5, 3, 13, 563, 3, 5, 37, 3, 7, 31, 3, 3, 5, 3, 3, 5, 3, 43, 163, 3, 5, 11,
   3, 29, 37, 3, 3, 11, 3, 7],
  [5, 3, 3, 17, 3, 5, 7, 3, 11, 23, 3, 13, 17, 3, 3, 5, 3, 3, 1171, 3, 5, 587, 3, 3, 13, 3, 3, 7, 3,
   17, 5, 3, 23, 593, 3, 5, 29, 3, 3, 149, 3, 7, 5, 3, 3, 5, 3, 3, 7, 3, 5, 29, 3, 3, 19, 3, 3, 41, 3,
   3, 5, 3, 7, 11, 3, 5, 23, 3, 3, 7, 3, 3, 31, 3, 11, 5, 3, 3, 23, 3, 5, 617, 3, 7, 1237, 3, 3, 37, 3,
   13, 5, 3, 19, 47, 3, 5, 11, 3, 41, 313, 3, 23, 13, 3, 7, 5, 3, 11, 97, 3, 5, 7, 3, 3, 17, 3, 43, 5,
   3, 3, 5, 3, 3, 11, 3, 5, 1279, 3],
  [13, 11, 3, 17, 7, 3, 31, 5, 3, 3, 29, 3, 5, 13, 3, 3, 1297, 3, 7, 23, 3, 19, 5, 3, 3, 7, 3, 5, 11,
   3, 3, 43, 3, 37, 11, 3, 3, 5, 3, 7, 19, 3, 5, 331, 3, 11, 7, 3, 3, 5, 3, 3, 5, 3, 17, 167, 3, 5,
   421901, 3, 7, 11, 3, 3, 5, 3, 3, 5, 3, 3, 37, 3, 5, 677, 3, 3, 23, 3, 11, 5, 3, 7, 5, 3, 3, 683, 3,
   5, 7, 3, 3, 13, 3, 41, 5, 3, 3, 5, 3, 31, 11, 3, 5, 173, 3, 17, 47, 3, 3, 7, 3, 11, 5, 3, 3, 349, 3,
   5, 1399, 3, 3, 701, 3, 7, 53, 3, 29, 5],
  [3, 3, 7, 3, 5, 11, 3, 19, 109, 3, 3, 17, 3, 3, 5, 3, 7, 23, 3, 5, 1429, 3, 3, 7, 3, 47, 19, 3, 13,
   5, 3, 3, 43, 3, 5, 19, 3, 7, 11, 3, 3, 13, 3, 3, 5, 3, 3, 41, 3, 5, 1459, 3, 23, 37, 3, 3, 29, 3, 7,
   5, 3, 3, 17, 3, 5, 7, 3, 13, 211, 3, 3, 11, 3, 3, 5, 3, 3, 743, 3, 5, 13, 3, 11, 19, 3, 29, 7, 3,
   41, 5, 3, 3, 19, 3, 5, 31, 3, 3, 23, 3, 7, 5, 3, 3, 5, 3, 13, 7, 3, 5, 7, 3, 3, 17, 3, 11, 5, 3, 43,
   5, 3, 7, 1531, 3, 5, 59, 3, 37],
  [7, 3, 17, 5, 3, 3, 5, 3, 3, 11, 3, 5, 19, 3, 7, 29, 3, 13, 5, 3, 11, 5, 3, 3, 913415, 3, 5, 53, 3,
   31, 13, 3, 3, 43, 3, 7, 5, 3, 47, 23, 3, 5, 7, 3, 29, 113, 3, 3, 5, 3, 19, 5, 3, 11, 37, 3, 5, 797,
   3, 3, 31, 3, 23, 7, 3, 3, 5, 3, 3, 13, 3, 5, 1609, 3, 3, 11, 3, 7, 5, 3, 53, 5, 3, 41, 7, 3, 5, 17,
   3, 3, 1627, 3, 3, 5, 3, 13, 5, 3, 7, 409, 3, 5, 29, 3, 17, 7, 3, 19, 11, 3, 37, 5, 3, 3, 0, 3, 5,
   827, 3, 7, 1657, 3, 31, 5, 3, 3, 5, 3],
  [3, 7, 3, 5, 47, 3, 13, 11, 3, 3, 17, 3, 7, 5, 3, 3, 41, 3, 5, 7, 3, 3, 241, 3, 11, 31, 3, 17, 5, 3,
   3, 53, 3, 5, 43, 3, 19, 41, 3, 3, 7, 3, 3, 5, 3, 13, 11, 3, 5, 23, 3, 47, 17, 3, 7, 19, 3, 11, 5, 3,
   3, 7, 3, 5, 19, 3, 3, 0, 3, 3, 5, 3, 23, 5, 3, 7, 59, 3, 5, 11, 3, 3, 7, 3, 13, 5, 3, 31, 5, 3, 11,
   439, 3, 5, 1759, 3, 7, 13, 3, 3, 5, 3, 3, 5, 3, 3, 11, 3, 5, 887, 3, 53, 11, 3, 3, 5, 3, 7, 5, 3,
   43, 19, 3, 5, 7, 3, 3, 0],
  [3, 17, 37, 3, 3, 5, 3, 59, 13, 3, 5, 11, 3, 23, 139, 3, 3, 7, 3, 3, 5, 3, 19, 227, 3, 5, 17, 3, 11,
   911, 3, 7, 41, 3, 13, 5, 3, 3, 7, 3, 5, 19, 3, 3, 11, 3, 3, 13, 3, 29, 5, 3, 7, 71, 3, 5, 43, 3, 3,
   7, 3, 11, 5, 3, 47, 5, 3, 3, 61, 3, 5, 233, 3, 7, 1867, 3, 37, 5, 3, 19, 5, 3, 23, 11, 3, 5, 13, 3,
   3, 53, 3, 3, 5, 3, 7, 5, 3, 3, 19, 3, 5, 7, 3, 17, 271, 3, 3, 29, 3, 3, 5, 3, 13, 37, 3, 5, 11, 3,
   3, 239, 3, 43, 7, 3, 3, 5, 3, 11],
  [23, 3, 5, 37, 3, 3, 41, 3, 7, 17, 3, 3, 5, 3, 53, 7, 3, 5, 277, 3, 3, 11, 3, 13, 5, 3, 17, 5, 3, 7,
   47, 3, 5, 977, 3, 3, 7, 3, 3, 5, 3, 3, 5, 3, 3, 983, 3, 5, 31, 3, 7, 17, 3, 3, 11, 3, 59, 5, 3, 37,
   17, 3, 5, 0, 3, 11, 29, 3, 41, 23, 3, 7, 5, 3, 3, 13, 3, 5, 7, 3, 3, 11, 3, 3, 19, 3, 3, 5, 3, 3,
   2011, 3, 5, 19, 3, 29, 37, 3, 11, 7, 3, 13, 5, 3, 3, 1013, 3, 5, 2029, 3, 31, 17, 3, 7, 13, 3, 3, 5,
   3, 3, 7, 3, 5, 61, 3, 3, 23, 3]
]

private def smallTest (p w : ℕ) : Bool :=
  let c := w % 4096
  let d := w / 4096
  decide (p < 5 ∨ p ∈ smallPrimes ∨ (1<c ∧ c<p ∧ c∣p)) ||
    (decide ((2≤c ∧ c.minFac=c) ∧ c ≠ 2 ∧ c ∣ p+1) &&
      (decide (c*c ∣ p+1) || decide (c < p ∧ c ∉ smallPrimes) ||
       decide ((2≤d ∧ d.minFac=d) ∧ d ≠ 2 ∧ d < p ∧ d ∣ p+1 ∧ c ∣ d+1)))

private def checkRange (start : ℕ) : List ℕ → Bool
  | [] => true
  | w::xs => smallTest start w && checkRange (start+2) xs

private lemma readRange {start j : ℕ} {xs : List ℕ} (lt : j<xs.length)
    (pass : checkRange start xs = true) : ∃ w, smallTest (start+2*j) w = true := by
  induction xs generalizing start j with
  | nil => simp at lt
  | cons w xs ih =>
    obtain ⟨here,tail⟩ := Bool.and_eq_true_iff.mp pass
    cases j with
    | zero => exact ⟨w,by simpa using here⟩
    | succ j =>
      have l : j<xs.length := by simpa using lt
      simpa only [Nat.mul_succ, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using ih l tail

private lemma blockAt_len : ∀ i : Fin 16, (blockAt i).length = 128 := by
  intro i
  fin_cases i <;> rfl

private theorem checkAll : ∀ i : Fin 16, checkRange (256 * i.val + 1) (blockAt i) = true := by
  intro i
  fin_cases i <;> decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
private lemma rowFor {p : ℕ} (odd : p % 2 = 1) (lim : p < 4096) : ∃ w, smallTest p w = true := by
  set i := p / 256 with hi
  have hi16 : i < 16 := by omega
  obtain ⟨j, hj⟩ : ∃ j, p = 256 * i + (2 * j + 1) := ⟨(p % 256 - 1) / 2, by omega⟩
  have l : j < (blockAt ⟨i, hi16⟩).length := by
    rw [blockAt_len]
    omega
  have eq : 256 * i + 1 + 2 * j = p := by omega
  simpa only [eq] using readRange l (checkAll ⟨i, hi16⟩)

private lemma gainMono {A B : Finset ℕ} (h : A ⊆ B) : gain A ≤ gain B := by
  apply Finset.prod_le_prod_of_subset_of_one_le h
  · intro p _; positivity
  · intro p _ _
    have : (0 : ℚ) ≤ 1/(p : ℚ) := by positivity
    linarith

private lemma smallCoverage {S : Finset ℕ} (hs : PureSupport S)
    (hi : gain S ≤ 125001/100000) : ∀ p ∈ S, p<4096 → p ∈ smallPrimes := by
  intro p
  induction p using Nat.strong_induction_on with
  | h p earlier =>
    intro hp lt
    have po := hs.oddPrime hp
    obtain ⟨w,chk⟩ := rowFor (Nat.odd_iff.mp (po.1.odd_of_ne_two po.2)) lt
    simp only [smallTest, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at chk
    rcases chk with (tiny | inside | ⟨lower,upper,div⟩) | ⟨⟨test,odd,div⟩,(sq | absent) | ⟨dtst,dt,dl,dp,dc⟩⟩
    · have p2 := po.1.two_le
      have podd := Nat.odd_iff.mp (po.1.odd_of_ne_two po.2)
      have pp : p=3 := by omega
      subst p
      have mono := gainMono (Finset.singleton_subset_iff.mpr hp)
      change (∏ p ∈ ({3} : Finset ℕ), (1+1/(p:ℚ))) ≤ gain S at mono
      norm_num at mono
      linarith
    · exact inside
    · have := (Nat.dvd_prime po.1).mp div
      omega
    · exact (hs.square hp (Nat.prime_def_minFac.mpr test) odd sq).elim
    · exact (absent.2 (earlier _ absent.1 (hs.closed hp (Nat.prime_def_minFac.mpr test) odd div) (by omega))).elim
    · have he := hs.unique hp (hs.closed hp (Nat.prime_def_minFac.mpr dtst) dt dp)
        (Nat.prime_def_minFac.mpr test) odd div dc
      omega

private def lowerGap : ℚ := 124999/100000
private def upperGap : ℚ := 125001/100000

private def endpointBound (F : Finset ℕ) : ℚ :=
  gain F * (ramp 4095 ^ F.card * (4096/4092))

private def allowNew (p : ℕ) (F : Finset ℕ) (possible : List ℕ) : Bool :=
  smallPrimes.all fun r => if r ∣ p+1 then
    decide ((r ∈ F ∨ r ∈ possible) ∧ ∀ y ∈ F, r ∣ y+1 → y=p)
  else true

private def scanPrefix (F : Finset ℕ) : List ℕ → Bool
  | [] => decide (endpointBound F < lowerGap)
  | p::xs =>
    scanPrefix F xs &&
    (!(decide (gain (insert p F) ≤ upperGap) && allowNew p F (p::xs)) || scanPrefix (insert p F) xs)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem validPrefixes : scanPrefix ∅ smallPrimes = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem smallPrimesFacts : smallPrimes.all
    (fun r => decide (r.Prime ∧ r ≠ 2 ∧ r < 4096)) = true := by decide +kernel

private theorem prefixSound {S F : Finset ℕ} (hs : PureSupport S) (high : gain S ≤ upperGap)
    (sub : F ⊆ S) (cutoff : ∀ r ∈ smallPrimes, r ∈ S → r ∈ F)
    (xs : List ℕ) (A : Finset ℕ) (current : A ⊆ F)
    (covered : ∀ r ∈ F, r ∈ A ∨ r ∈ xs)
    (pass : scanPrefix A xs = true) : endpointBound F < lowerGap := by
  induction xs generalizing A with
  | nil =>
    have eq : F=A := Finset.Subset.antisymm (fun r hr => (covered r hr).resolve_right (by simp)) current
    subst F
    exact of_decide_eq_true pass
  | cons p xs ih =>
    obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp pass
    by_cases present : p ∈ F
    · have next : insert p A ⊆ F := Finset.insert_subset present current
      have ok : allowNew p A (p::xs) = true := by
        apply List.all_eq_true.mpr
        intro r hr
        split
        next hd =>
          obtain ⟨prime,odd,_⟩ := of_decide_eq_true (List.all_eq_true.mp smallPrimesFacts r hr)
          apply decide_eq_true
          exact ⟨covered r (cutoff r hr (hs.closed (sub present) prime odd hd)),
            fun y hy dy => hs.unique (sub (current hy)) (sub present) prime odd dy hd⟩
        next => rfl
      have cap : decide (gain (insert p A) ≤ upperGap) = true :=
        decide_eq_true (le_trans (gainMono (Finset.Subset.trans next sub)) high)
      have go : scanPrefix (insert p A) xs = true := by simpa [ok,cap] using right
      apply ih _ next _ go
      intro r hr
      rcases covered r hr with h | h
      · exact Or.inl (Finset.mem_insert_of_mem h)
      · rcases List.mem_cons.mp h with rfl | later
        · exact Or.inl (Finset.mem_insert_self ..)
        · exact Or.inr later
    · apply ih _ current _ left
      intro r hr
      rcases covered r hr with h | h
      · exact Or.inl h
      · rcases List.mem_cons.mp h with rfl | h
        · exact (present hr).elim
        · exact Or.inr h

private lemma pureGap {S : Finset ℕ} (hs : PureSupport S) (hi : gain S ≤ upperGap) :
    gain S < lowerGap := by
  let F := S.filter fun p => p < 4096
  have sub : F ⊆ S := Finset.filter_subset .. 
  have cap := forestTail (F := F) hs 4095 4095 (by decide) (by decide)
    (by
      intro p hp
      have ⟨a,b⟩ := Finset.mem_sdiff.mp hp
      have h : ¬p<4096 := fun l => b (Finset.mem_filter.mpr ⟨a,l⟩)
      omega)
    (by
      intro p hp _
      have ⟨a,b⟩ := Finset.mem_sdiff.mp hp
      have h : ¬p<4096 := fun l => b (Finset.mem_filter.mpr ⟨a,l⟩)
      omega)
  have lim := prefixSound hs hi sub
    (fun r hr inS => Finset.mem_filter.mpr ⟨inS,(of_decide_eq_true (List.all_eq_true.mp smallPrimesFacts r hr)).2.2⟩)
    smallPrimes ∅ (Finset.empty_subset _)
    (fun r hr => Or.inr (smallCoverage hs hi r (sub hr) (Finset.mem_filter.mp hr).2)) validPrefixes
  have eg : gain F * gain (S \ F) = gain S := by
    unfold gain
    rw [mul_comm, Finset.prod_sdiff sub]
  have nonneg : 0 ≤ gain F := Finset.prod_nonneg fun _ _ => by positivity
  calc
    gain S = gain F * gain (S \ F) := eg.symm
    _ ≤ endpointBound F := by
      simpa [endpointBound, show ((4095:ℚ)+1)/((4095:ℚ)-3)=4096/4092 by norm_num] using mul_le_mul_of_nonneg_left cap nonneg
    _ < lowerGap := lim

private lemma powerOfTwoOfDivides {w i : ℕ} (h : w ∣ 2^i) : ∃ j : ℕ, w=2^j := by
  apply two_pow_of_no_odd_prime
  intro r pr nr rd
  exact nr ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp (pr.dvd_of_dvd_pow (rd.trans h)))

private lemma pureBalance {S : Finset ℕ} {d b : ℕ} (odd : ∀ p ∈ S, p.Prime ∧ p ≠ 2)
    (eqn : BalanceAt S d (2^b)) : PureSupport S := by
  have sf : Squarefree (∏ p ∈ S,p) := by
    apply Finset.squarefree_prod_of_pairwise_isCoprime _ (fun p hp => (odd p hp).1.squarefree)
    intro x hx y hy neq
    exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (odd x hx).1 (odd y hy).1).mpr neq)
  have reduction {r : ℕ} (prime : r.Prime) (two : r ≠ 2) :
      Nat.Coprime r (2^b) := ((Nat.coprime_primes prime Nat.prime_two).mpr two).pow_right _
  have clean {r : ℕ} (prime : r.Prime) (two : r ≠ 2) : ¬r*r ∣ d*∏ p ∈ S,(p+1) := by
    intro hd
    rw [eqn] at hd
    have cc := (reduction prime two).mul_left (reduction prime two)
    exact Nat.squarefree_iff_prime_squarefree.mp sf r prime (cc.dvd_of_dvd_mul_left hd)
  refine ⟨fun h => odd _ h, ?_, ?_, ?_⟩
  · intro p r hp pr two div
    have hd := (div.trans (Finset.dvd_prod_of_mem (fun p => p+1) hp)).mul_left d
    rw [eqn] at hd
    have divides := (reduction pr two).dvd_of_dvd_mul_left hd
    obtain ⟨q,hq,qr⟩ := (Prime.dvd_finsetProd_iff pr.prime _).mp divides
    exact ((Nat.prime_dvd_prime_iff_eq pr (odd q hq).1).mp qr) ▸ hq
  · intro p q r hp hq pr two a b
    by_contra ne
    have sub : ({p,q} : Finset ℕ) ⊆ S := Finset.insert_subset hp (Finset.singleton_subset_iff.mpr hq)
    have mult := Finset.prod_dvd_prod_of_subset _ _ (fun y => y+1) sub
    have pair : r*r ∣ ∏ y ∈ ({p,q} : Finset ℕ),(y+1) := by
      simpa [ne] using Nat.mul_dvd_mul a b
    exact clean pr two ((pair.trans mult).mul_left d)
  · intro p r hp pr two dd
    exact clean pr two ((dd.trans (Finset.dvd_prod_of_mem (fun y => y+1) hp)).mul_left d)

private lemma gainEquation {S : Finset ℕ} {d o : ℕ} (pos : ∀ p ∈ S, 0<p)
    (bal : BalanceAt S d o) : (d : ℚ) * gain S = o := by
  have rewriteOne {p : ℕ} (hp : 0<p) : 1+1/(p : ℚ) = ((p : ℚ)+1)/p := by
    have hn : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne'
    field_simp
  have hprod : (∏ p ∈ S, (p : ℚ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p hp => by exact_mod_cast (pos p hp).ne'
  unfold BalanceAt at bal
  have eqr : (d : ℚ)*(∏ p ∈ S, ((p : ℚ)+1)) = o*∏ p ∈ S,(p : ℚ) := by
    simpa only [Nat.cast_mul, Nat.cast_prod, Nat.cast_add, Nat.cast_one, id_eq] using congrArg (fun n : ℕ => (n : ℚ)) bal
  unfold gain
  rw [Finset.prod_congr rfl (fun p hp => rewriteOne (pos p hp)), Finset.prod_div_distrib, ← mul_div_assoc]
  exact (div_eq_iff hprod).mpr eqr

private lemma gainAtLeastOne (S : Finset ℕ) : 1 ≤ gain S := by
  apply Finset.one_le_prod
  intro p _
  have : (0 : ℚ) ≤ 1/(p : ℚ) := by positivity
  linarith

private lemma terminalGap {S : Finset ℕ} (hS : PureSupport S) {k : ℕ} (k3 : 3≤k)
    (upper : gain S < 1+1/((2:ℚ)^k-1))
    (first : ¬(2^(k+1)-1 : ℕ).Prime) (second : ¬(2^(k+2)-1 : ℕ).Prime) :
    gain S ≤ (2:ℚ)^(k+3)/((2:ℚ)^(k+3)-4) := by
  have positive : 8 ≤ (2:ℕ)^k := Nat.pow_le_pow_right (by decide : 0<2) k3
  have zp : 8 ≤ (2:ℚ)^k := by exact_mod_cast positive
  have large {p : ℕ} (hp : p ∈ S) : 2^k ≤ p := by
    have single := gainMono (Finset.singleton_subset_iff.mpr hp)
    have pq : (0:ℚ)<p := by exact_mod_cast (hS.oddPrime hp).1.pos
    simp only [gain, Finset.prod_singleton] at single
    change 1+1/(p:ℚ) ≤ gain S at single
    have inverse : 1/(p:ℚ) < 1/((2:ℚ)^k-1) := by linarith
    have qr := (div_lt_div_iff₀ pq (by linarith : 0 < (2:ℚ)^k-1)).mp inverse
    have qr' : (2:ℚ)^k < p+1 := by linarith
    exact Nat.le_of_lt_succ (by exact_mod_cast qr')
  let M := (2:ℕ)^(k+3)-1
  have mg : 8 ≤ (2:ℕ)^(k+3) := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 3≤k+3)
  have cap := forestTail (F:=∅) hS M 4 (by dsimp [M]; omega) (by decide)
    (fun p hp => by have := large (Finset.mem_sdiff.mp hp).1; omega)
    (by
      intro p hp ⟨j,eqj⟩
      have member := (Finset.mem_sdiff.mp hp).1
      have pbig := large member
      have less : k<j := by
        by_contra! h
        have := Nat.pow_le_pow_right (by decide : 0<2) h
        omega
      have jp : (2^j-1 : ℕ).Prime := by rw [←eqj]; simpa using (hS.oddPrime member).1
      have bound : k+3≤j := by
        by_contra! h
        have : j=k+1 ∨ j=k+2 := by omega
        rcases this with rfl | rfl
        · exact first jp
        · exact second jp
      have := Nat.pow_le_pow_right (by decide : 0<2) bound
      dsimp [M]
      omega)
  have mq : (M : ℚ) = (2:ℚ)^(k+3)-1 := by
    dsimp [M]
    rw [Nat.cast_sub (by omega)]
    norm_num
  norm_num [mq, sub_sub, add_assoc] at cap
  exact cap

private def auroraU (q : ℕ) : ℕ :=
  let s := 2^q+1+2^((q+1)/2)
  if 5 ∣ s then 2^q+1-2^((q+1)/2) else s

private def auroraV (q : ℕ) : ℕ := (2^(2*q)+1)/(5*auroraU q)

private abbrev numericalFacts (q : ℕ) : Prop :=
  let u := auroraU q
  let v := auroraV q
  let h := (q-1)/2
  let z := 2^(q-2)
  5*(u*v)=2^(2*q)+1 ∧ 0<u ∧ 0<v ∧ 3≤q ∧ 2*q+8≤20000 ∧
  z<2*v ∧ 125*v≤128*z ∧ 124999*v≤100000*z ∧ 100000*z≤125001*v ∧
  ((2^q < u ∧ 125*u≤128*2^q) ∨
    (2^q<2*u ∧ 125*u≤128*2^q ∧ 3≤h ∧
     2^q*(2^h-1)<u*2^h ∧ u*2^(h+3)<2^q*(2^(h+3)-4) ∧
     ¬(h+1).Prime ∧ ¬(h+2).Prime)) ∧
  (2*q+1=14423 ∨ ¬(2*q+1).Prime) ∧ ¬(2*q+2).Prime

private def sixIndices : List ℕ := [5227,5323,5939,7211,7243,7321]

set_option maxRecDepth 15000 in
private theorem numericalTable : sixIndices.all (fun q => decide (numericalFacts q)) = true := by
  decide +kernel

private lemma gapBetweenPowers {j b d : ℕ} (lb : d ≤ 2^b) (ub : 64*2^b < 125*d)
    (low : 2^j<2*d) (high : 125*d ≤ 128*2^j) : b=j := by
  rcases lt_trichotomy b j with small | eq | big
  · have e := Nat.pow_le_pow_right (by decide : 0<2) (show b+1≤j by omega)
    rw [pow_succ] at e
    omega
  · exact eq
  · have e := Nat.pow_le_pow_right (by decide : 0<2) (show j+1≤b by omega)
    rw [pow_succ] at e
    omega

private lemma noDyad {j b d : ℕ} (lb : d ≤ 2^b) (ub : 64*2^b < 125*d)
    (low : 2^j<d) (high : 125*d ≤ 128*2^j) : False := by
  have eq := gapBetweenPowers lb ub (by omega : 2^j<2*d) high
  subst b
  omega

private lemma pureCapClash {S : Finset ℕ} {k d o : ℕ} (hs : PureSupport S) (k3 : 3≤k)
    (dp : 0<d) (eqn : (d : ℚ)*gain S=o)
    (small : o*(2^k-1) < d*2^k) (big : d*2^(k+3) < o*(2^(k+3)-4))
    (f1 : ¬(2^(k+1)-1 : ℕ).Prime) (f2 : ¬(2^(k+2)-1 : ℕ).Prime) : False := by
  have t : 8 ≤ (2:ℕ)^k := Nat.pow_le_pow_right (by decide : 0<2) k3
  have v : 8 ≤ (2:ℕ)^(k+3) := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 3≤k+3)
  have tQ : 8 ≤ (2:ℚ)^k := by exact_mod_cast t
  have vQ : 8 ≤ (2:ℚ)^(k+3) := by exact_mod_cast v
  have dpQ : (0:ℚ)<d := by exact_mod_cast dp
  have s : (o:ℚ)*((2:ℚ)^k-1) < d*(2:ℚ)^k := by
    have h : (o:ℚ)*((2^k-1:ℕ):ℚ) < d*((2^k:ℕ):ℚ) := by exact_mod_cast small
    simpa [Nat.cast_sub (show 1≤(2:ℕ)^k by omega)] using h
  have b : (d:ℚ)*(2:ℚ)^(k+3) < o*((2:ℚ)^(k+3)-4) := by
    have h : (d:ℚ)*((2^(k+3):ℕ):ℚ) < o*((2^(k+3)-4:ℕ):ℚ) := by exact_mod_cast big
    simpa [Nat.cast_sub (show 4≤(2:ℕ)^(k+3) by omega)] using h
  have geq : gain S=(o:ℚ)/d := (eq_div_iff dpQ.ne').mpr (by simpa [mul_comm] using eqn)
  have ul : gain S < 1+1/((2:ℚ)^k-1) := by
    have f : 1+1/((2:ℚ)^k-1)=(2:ℚ)^k/((2:ℚ)^k-1) := by
      field_simp [show (2:ℚ)^k-1 ≠ 0 by linarith] <;> ring
    rw [geq,f,div_lt_div_iff₀ dpQ (by linarith)]
    nlinarith only [s]
  have lim := terminalGap hs k3 ul f1 f2
  rw [geq, div_le_div_iff₀ dpQ (by linarith)] at lim
  linarith

private lemma weightedBinary {o a : ℕ} (div : o ∣ 2^a*25) (miss : ¬5∣o) : ∃ b, o=2^b := by
  have cop5 : Nat.Coprime o 5 := (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 5)).mpr miss |>.symm
  have cop25 : Nat.Coprime o 25 := cop5.pow_right 2
  exact powerOfTwoOfDivides (cop25.dvd_of_dvd_mul_right div)

private lemma residualNumerics {w e h : ℕ} (ep : 3≤e) (hfour : 4≤h) (bal : w*(2^e+1)=h*2^e+1) :
    h*(2^e-1)<w*2^e ∧ w*2^(e+3)<h*(2^(e+3)-4) := by
  let t := (2:ℕ)^e
  have ht : 8≤t := Nat.pow_le_pow_right (by decide : 0<2) ep
  change w*(t+1)=h*t+1 at bal
  change h*(t-1)<w*t ∧ _
  rw [pow_add, show (2:ℕ)^3=8 by decide]
  change _ ∧ w*(t*8)<h*(t*8-4)
  zify [show 1≤t by omega, show 4≤t*8 by omega] at bal ht hfour ⊢
  constructor
  · apply lt_of_mul_lt_mul_right (a := (t:ℤ)+1) _ (by omega)
    nlinarith only [congrArg (fun z : ℤ => z*t) bal, ht, hfour]
  · apply lt_of_mul_lt_mul_right (a := (t:ℤ)+1) _ (by omega)
    nlinarith only [congrArg (fun z : ℤ => z*(t*8)) bal, ht, hfour,
      mul_nonneg (show 0≤(h:ℤ)-4 by omega) (show 0≤(t:ℤ)-1 by omega)]

private lemma removeFixedNodes {a q w : ℕ} {P : Finset ℕ} (a6 : 6 ≤ a)
    (balance : (2^a+1)*(1+5^4)*(∏ p ∈ P,(p+1)) = 2^(a+1)*5^4*(∏ p ∈ P,p))
    (root : 313 ∈ P) (middle : 157 ∈ P) (base : 79 ∈ P)
    (split : 5*(auroraU q*auroraV q)=2^(2*q)+1) (wEq : (2^(2*q)+1)*w=2^a+1) :
    ∃ T ⊆ P, BalanceAt T (auroraU q*auroraV q*w) (2^(a-6)*25) := by
  let K : Finset ℕ := {313,157,79}
  have sub : K ⊆ P := Finset.insert_subset root (Finset.insert_subset middle (Finset.singleton_subset_iff.mpr base))
  refine ⟨P \ K, Finset.sdiff_subset, ?_⟩
  have plus : (∏ p ∈ K,(p+1)) = 314*158*80 := by decide
  have original : (∏ p ∈ K,p) = 313*157*79 := by decide
  have inc := Finset.prod_sdiff (f:=fun p => p+1) sub
  have value := Finset.prod_sdiff (f:=fun p => p) sub
  rw [plus] at inc
  rw [original] at value
  have powShift : (2:ℕ)^(a+1) = 2^(a-6)*128 := by
    rw [show a+1=(a-6)+7 by omega, pow_add]
    norm_num
  rw [←inc,←value,powShift,←wEq,←split] at balance
  unfold BalanceAt
  ring_nf at balance ⊢
  omega

private lemma wholeCap {a q w : ℕ} {P : Finset ℕ} (odd : ∀ p ∈ P,p.Prime ∧ p≠2)
    (a6 : 6≤a) (split : 5*(auroraU q*auroraV q)=2^(2*q)+1)
    (wEq : (2^(2*q)+1)*w=2^a+1)
    (bal : BalanceAt P (auroraU q*auroraV q*w) (2^(a-6)*25)) :
    gain P < 125/64 := by
  have eq := gainEquation (fun p hp => (odd p hp).1.pos) bal
  have mulQ : (5:ℚ) * ((auroraU q : ℚ) * auroraV q * w) = (2:ℚ)^a+1 := by
    exact_mod_cast (show 5*(auroraU q*auroraV q*w)=2^a+1 by rw [←wEq,←split]; ring)
  have expQ : (2:ℚ)^a = (2:ℚ)^(a-6)*64 := by
    conv_lhs => rw [show a=(a-6)+6 by omega, pow_add]
    norm_num
  push_cast at eq
  have one := gainAtLeastOne P
  have full : ((2:ℚ)^a+1)*gain P = (2:ℚ)^(a-6)*125 := by
    rw [←mulQ,mul_assoc,eq]
    ring
  rw [expQ] at full
  by_contra! bad
  have nonneg := mul_nonneg (show 0≤gain P-125/64 by linarith) (show 0≤(2:ℚ)^(a-6) by positivity)
  nlinarith only [full,one,nonneg]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem badTerminal : ¬(2^14423-1 : ℕ).Prime := by
  intro h
  have test := lucas_lehmer_necessity 14423 (by decide) h
  exact LucasLehmer.norm_num_ext.testFalseHelper 14423 (by decide) (by decide +kernel) test

private lemma outputBounds {P T : Finset ℕ} {d o : ℕ} (odd : ∀ p ∈ P,p.Prime ∧ p≠2)
    (sub : T ⊆ P) (dp : 0<d) (bal : BalanceAt T d o) (cap : gain P<125/64) :
    d≤o ∧ 64*o<125*d := by
  have eq := gainEquation (fun p hp => (odd p (sub hp)).1.pos) bal
  have pos : (0:ℚ)<d := by exact_mod_cast dp
  constructor
  · have h := mul_le_mul_of_nonneg_left (gainAtLeastOne T) pos.le
    rw [eq,mul_one] at h
    exact_mod_cast h
  · have h := mul_lt_mul_of_pos_left ((gainMono sub).trans_lt cap) pos
    rw [eq] at h
    exact_mod_cast (show (64:ℚ)*o<125*d by linarith)

private lemma intervalClash {S : Finset ℕ} {d b : ℕ} (odd : ∀ p ∈ S,p.Prime ∧ p≠2)
    (dp : 0<d) (bal : BalanceAt S d (2^b)) (lo : 124999*d ≤ 100000*2^b)
    (hi : 100000*2^b ≤ 125001*d) : False := by
  have eq := gainEquation (fun p hp => (odd p hp).1.pos) bal
  push_cast at eq
  have g : gain S=(2:ℚ)^b/d := (eq_div_iff (by exact_mod_cast dp.ne' : (d:ℚ)≠0)).mpr (by simpa [mul_comm] using eq)
  have upper : gain S ≤ upperGap := by
    rw [g,upperGap,div_le_div_iff₀ (by exact_mod_cast dp) (by norm_num)]
    exact_mod_cast (by simpa [mul_comm] using hi : 2^b*100000≤125001*d)
  have lower : lowerGap ≤ gain S := by
    rw [g,lowerGap,div_le_div_iff₀ (by norm_num) (by exact_mod_cast dp)]
    exact_mod_cast (by simpa [mul_comm] using lo : 124999*d≤2^b*100000)
  exact (pureGap (pureBalance odd bal) upper).not_ge lower

private lemma jointExponent {x e b : ℕ} (e6 : 6≤e) (eqn : 5*x=2^e+1)
    (low : x≤25*2^b) (high : 64*(25*2^b)<125*x) : b=e-6 := by
  have shift : (2:ℕ)^e=64*2^(e-6) := by
    conv_lhs => rw [show e=6+(e-6) by omega,pow_add]
    norm_num
  rcases lt_trichotomy b (e-6) with small | same | large
  · have le := Nat.pow_le_pow_right (by decide : 0<2) (show b+1≤e-6 by omega)
    rw [pow_succ] at le
    omega
  · exact same
  · have le := Nat.pow_le_pow_right (by decide : 0<2) (show e-6+1≤b by omega)
    rw [pow_succ] at le
    have powPos : 0<(2:ℕ)^(e-6) := by positivity
    omega

private lemma sixImpossible {a q w : ℕ} {P : Finset ℕ} (index : q ∈ sixIndices)
    (large : 20000<a) (odd : ∀ p ∈ P,p.Prime ∧ p≠2)
    (wEq : (2^(2*q)+1)*w=2^a+1)
    (bal : BalanceAt P (auroraU q*auroraV q*w) (2^(a-6)*25)) : False := by
  obtain ⟨shape,up,vp,q3,range,zlow,zhigh,vlow,vhigh,umode,cf1,cf2⟩ :=
    of_decide_eq_true (List.all_eq_true.mp numericalTable q index)
  let u := auroraU q
  let v := auroraV q
  have cap := wholeCap odd (by omega) shape wEq bal
  obtain ⟨T,W,t,o,_,un,global,bt,bw⟩ := splitBalanceAt P odd (u*v) w _ bal
  have tp : T ⊆ P := un ▸ Finset.subset_union_left
  have wp : W ⊆ P := un ▸ Finset.subset_union_right
  have ot : ∀ p ∈ T, p.Prime ∧ p ≠ 2 := fun p hp => odd p (tp hp)
  obtain ⟨L,R,l,r,_,lr,inner,bl,br⟩ := splitBalanceAt T ot u v _ bt
  have lp : L ⊆ P := Finset.Subset.trans (lr ▸ Finset.subset_union_left) tp
  have rp : R ⊆ P := Finset.Subset.trans (lr ▸ Finset.subset_union_right) tp
  have all : l*r*o=2^(a-6)*25 := by rw [inner,global]
  have left5 : 5∣l := by
    by_contra miss
    have div : l ∣ 2^(a-6)*25 := ⟨r*o, by rw [←all]; ring⟩
    obtain ⟨b,rfl⟩ := weightedBinary div miss
    obtain ⟨lb,ub⟩ := outputBounds odd lp up bl cap
    rcases umode with ⟨lo,hi⟩ | ⟨lo,hi,k3,small,big,np,nq⟩
    · exact noDyad lb ub lo hi
    · have be := gapBetweenPowers lb ub lo hi
      subst b
      have ol : ∀ p ∈ L, p.Prime ∧ p≠2 := fun p hp => odd p (lp hp)
      exact pureCapClash (pureBalance ol bl) k3 up (gainEquation (fun p hp => (ol p hp).1.pos) bl)
        small big (fun h => np (Nat.Prime.of_mersenne h)) (fun h => nq (Nat.Prime.of_mersenne h))
  have right5 : 5∣r := by
    by_contra miss
    have div : r ∣ 2^(a-6)*25 := ⟨l*o, by rw [←all]; ring⟩
    obtain ⟨b,rfl⟩ := weightedBinary div miss
    obtain ⟨lb,ub⟩ := outputBounds odd rp vp br cap
    have be := gapBetweenPowers lb ub zlow zhigh
    subst b
    exact intervalClash (fun p hp => odd p (rp hp)) vp br vlow vhigh
  obtain ⟨x,hx⟩ := left5
  obtain ⟨y,hy⟩ := right5
  have reduced : x*y*o=2^(a-6) := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0<25)
    calc
      25*(x*y*o) = l*r*o := by rw [hx,hy]; ring
      _ = 25*2^(a-6) := by rw [all,mul_comm]
  obtain ⟨b,bin⟩ := powerOfTwoOfDivides (show x*y∣2^(a-6) from ⟨o,reduced.symm⟩)
  have te : t=25*2^b := by rw [←inner,hx,hy,←bin]; ring
  have uvp : 0<u*v := Nat.mul_pos up vp
  have bounds := outputBounds odd tp uvp bt cap
  rw [te] at bounds
  have be := jointExponent (by omega : 6≤2*q) shape bounds.1 bounds.2
  have oEq : o=2^(a-2*q) := by
    rw [bin,be] at reduced
    apply Nat.eq_of_mul_eq_mul_left (by positivity : 0<(2:ℕ)^(2*q-6))
    rw [reduced,←pow_add]
    congr 1
    omega
  rw [oEq] at bw
  have h4 : 4≤(2:ℕ)^(a-2*q) := Nat.pow_le_pow_right (by decide : 0<2) (show 2≤a-2*q by omega)
  have re : w*(2^(2*q)+1)=2^(a-2*q)*2^(2*q)+1 := by
    rw [mul_comm w,wEq,←pow_add, Nat.sub_add_cancel (by omega : 2*q≤a)]
  have near := residualNumerics (by omega : 3≤2*q) h4 re
  have ow : ∀ p ∈ W,p.Prime ∧ p≠2 := fun p hp => odd p (wp hp)
  have wpos : 0<w := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at wEq
  apply pureCapClash (pureBalance ow bw) (by omega : 3≤2*q) wpos
    (gainEquation (fun p hp => (ow p hp).1.pos) bw) near.1 near.2
  · rcases cf1 with e | h
    · simpa only [e] using badTerminal
    · exact fun h' => h (Nat.Prime.of_mersenne h')
  · exact fun h' => cf2 (Nat.Prime.of_mersenne h')
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R3_H1_R1_H2_R1_H2_R1.H1 := by
  refine ⟨20000, ?_⟩
  intro n perfect repeated level parity _ _ _ _ _ outside somePrime
  obtain ⟨q,prime,lower,upper,divisor⟩ := somePrime
  have inList : q ∈ multipliers := by
    by_contra omitted
    exact outside q prime lower upper omitted divisor
  obtain ⟨support,_,balance⟩ := setup perfect repeated
  rw [level] at balance
  obtain ⟨next,bin,unique,_,_,_,tern,_⟩ := facts support hK54 balance
  have oddIndex : q % 2 = 1 := prime.odd_of_ne_two (by omega) |> Nat.odd_iff.mp
  have divides := tpd (mod_of_dvd_two_mod_four divisor oddIndex parity)
  let P := (n.primeFactors.erase 2).filter (fun p => p ∉ ({5} : Finset ℕ))
  have rules : SieveRules (sourceAt q) P :=
    { binary := fun r pr h2 h5 h => bin r pr h2 (by simpa using h5) (h.trans divides)
      fixedSeed := tern 313 (by norm_num) (by decide) (by decide) (by decide)
      successor := fun r pr h2 h5 hv edge => next r pr h2 (by simpa using h5) _ hv edge
      oneDonor := fun hr ht a b => unique 3 (by decide) (by decide) (by decide) _ hr _ ht a b
      noSquare := fun r pr h2 h5 F sub duplicate => kill_sq support balance divides sub pr h2 h5 duplicate }
  by_contra! large
  have row := List.all_eq_true.mp covered q inList
  simp only [Bool.or_eq_true, List.any_eq_true, beq_iff_eq, List.contains_iff_mem] at row
  rcases row with (⟨p,mem,eqn⟩ | ⟨c,mem,eqn⟩) | exc
  · subst q
    exact separated rules (List.all_eq_true.mp goodPairs p mem)
  · subst q
    exact chainImpossible rules (List.all_eq_true.mp goodChains c mem)
  · have inSix : q ∈ sixIndices := exc
    have shape := of_decide_eq_true (List.all_eq_true.mp numericalTable q inSix)
    have root := rules.fixedSeed
    have mid := rules.successor 157 (by decide) (by decide) (by decide) root (by decide)
    have floor := rules.successor 79 (by decide) (by decide) (by decide) mid (by decide)
    obtain ⟨w,hw⟩ := divides
    obtain ⟨T,sub,bt⟩ := removeFixedNodes (by omega) balance root mid floor shape.1 hw.symm
    exact sixImpossible inSix large (fun p hp => support p (sub hp)) hw.symm bt
