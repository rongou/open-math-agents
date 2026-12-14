import OMAStatements.S_oeis_a192820

/-!
# The sharp factor seven for derived Ramanujan primes

T. D. Noe's conjecture reduces to two explicit dyadic estimates for the
ordinary prime-counting function. The proof counts first-level thresholds
by a tail minimum, compares the two levels of dyadic intervals, and checks
the remaining 941 inputs by exact trial division. The estimates themselves
follow in ordinary mathematics from Dusart's Theorem 6.9 and a finite sieve.
-/

namespace OMA.R_oeis_a192820_R1

section
open Nat Filter OMA.S_oeis_a192820
open scoped Classical

def H1 : Prop := ∀ x : ℕ, 941 ≤ x → 7 * primeCounting (x/2) ≤ 4 * primeCounting x
def H2 : Prop := ∀ x : ℕ, 470 ≤ x → primeCounting x ≤ 2 * primeCounting (x/2)

lemma grows (h : H1) : Tendsto halfCount atTop atTop := by
  apply tendsto_atTop.mpr
  intro k
  obtain ⟨b,hb⟩ := eventually_atTop.mp (tendsto_primeCounting.eventually_ge_atTop (7*k))
  exact eventually_atTop.mpr ⟨max 941 b, fun y hy => by
    have hy' := h y (le_trans (le_max_left _ _) hy)
    have hc := hb y (le_trans (le_max_right _ _) hy)
    unfold halfCount
    omega⟩

lemma one_step (x : ℕ) : halfCount (x+1) ≤ halfCount x + 1 := by
  have hs : primeCounting (x+1) = primeCounting x + (if (x+1).Prime then 1 else 0) :=
    Nat.count_succ _ _
  have hm := monotone_primeCounting (show x/2 ≤ (x+1)/2 by omega)
  unfold halfCount
  split at hs <;> omega

lemma thr_le_iff (hu : Tendsto halfCount atTop atTop) (x n : ℕ) :
    R n ≤ x ↔ ∀ y≥x, n≤halfCount y := by
  constructor
  · intro hx y hy
    exact Nat.sInf_mem ((show ∃ m : ℕ, ∀ y, m ≤ y → n ≤ halfCount y from eventually_atTop.mp (hu.eventually_ge_atTop n))) y (hx.trans hy)
  · exact fun hx => Nat.sInf_le (show x ∈ {m : ℕ | ∀ y, m ≤ y → n ≤ halfCount y} from hx)

lemma attained (hu : Tendsto halfCount atTop atTop) (n : ℕ) (hn : 1≤n) :
    0<R n ∧ halfCount (R n)=n := by
  have tr := Nat.sInf_mem ((show ∃ m : ℕ, ∀ y, m ≤ y → n ≤ halfCount y from eventually_atTop.mp (hu.eventually_ge_atTop n)))
  change R n ∈ {m : ℕ | ∀ y, m ≤ y → n ≤ halfCount y} at tr
  have val := tr _ le_rfl
  have zero : halfCount 0=0 := by simp [halfCount]
  have pos : 0<R n := by
    by_contra! h
    have he : R n=0 := by omega
    rw [he,zero] at val
    omega
  have prev : halfCount (R n-1)<n := by
    by_contra! h
    have before : R n ≤ R n-1 := (thr_le_iff hu _ _).mpr (by
      intro y hy
      by_cases h' : y=R n-1
      · simpa only [h'] using h
      · exact tr y (by omega))
    omega
  have step := one_step (R n-1)
  rw [Nat.sub_add_cancel pos] at step
  exact ⟨pos,by omega⟩

lemma prefix_ge (hu : Tendsto halfCount atTop atTop) (x n : ℕ)
    (tail_bound : ∀ y≥x,n≤halfCount y) : n≤((Finset.Ioc 0 x).filter IsRamanujanPrime).card := by
  classical
  have maps : Set.MapsTo (R) (Finset.Ioc 0 n : Finset ℕ)
      ((Finset.Ioc 0 x).filter IsRamanujanPrime) := by
    intro j hj
    rcases Finset.mem_Ioc.mp hj with ⟨j0,jn⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨(attained hu j j0).1,
      (thr_le_iff hu _ _).mpr (fun y hy => jn.trans (tail_bound y hy))⟩,⟨j,j0,rfl⟩⟩
  have inj : Set.InjOn (R) (Finset.Ioc 0 n : Finset ℕ) := by
    intro j hj k hk h
    have a := (attained hu j (Finset.mem_Ioc.mp hj).1).2
    have b := (attained hu k (Finset.mem_Ioc.mp hk).1).2
    rw [h] at a
    omega
  simpa using Finset.card_le_card_of_injOn _ maps inj

lemma prefix_le (hu : Tendsto halfCount atTop atTop) (x y : ℕ) (hxy : x≤y) :
    ((Finset.Ioc 0 x).filter IsRamanujanPrime).card≤halfCount y := by
  classical
  have sub : (Finset.Ioc 0 x).filter IsRamanujanPrime ⊆
      (Finset.Ioc 0 (halfCount y)).image (R) := by
    intro v hv
    obtain ⟨hx,⟨j,hj,rfl⟩⟩ := Finset.mem_filter.mp hv
    exact Finset.mem_image.mpr ⟨j,Finset.mem_Ioc.mpr ⟨hj,
      ((thr_le_iff hu _ _).mp (Finset.mem_Ioc.mp hx).2) y hxy⟩,rfl⟩
  simpa using (Finset.card_le_card sub).trans Finset.card_image_le

/-- The number of permanent thresholds already
seen equals the smallest dyadic window count in the entire remaining tail. -/
theorem prefix_eq_tail_min (hu : Tendsto halfCount atTop atTop) (x : ℕ) :
    IsLeast {v : ℕ | ∃ y≥x,halfCount y=v} (((Finset.Ioc 0 x).filter IsRamanujanPrime).card) := by
  let T : Set ℕ := {v | ∃ y≥x,halfCount y=v}
  have mem : sInf T∈T := Nat.sInf_mem ⟨halfCount x,x,le_rfl,rfl⟩
  obtain ⟨z,hz,hv⟩ := mem
  have a := prefix_le hu x z hz
  have b := prefix_ge hu x (sInf T) (fun y hy => Nat.sInf_le (show halfCount y∈T from ⟨y,hy,rfl⟩))
  have e : ((Finset.Ioc 0 x).filter IsRamanujanPrime).card = sInf T := by omega
  refine ⟨⟨z,hz,hv.trans e.symm⟩,?_⟩
  rintro u ⟨y,hy,rfl⟩
  exact prefix_le hu x y hy
end

section
open Nat OMA.S_oeis_a192820

lemma trial (n : ℕ) (hn : n ≤ 941) : n.Prime ↔
    (decide (2 ≤ n) && (List.range 30).all fun t =>
      decide ((t+2)*(t+2) ≤ n → n % (t+2) ≠ 0)) = true := by
  simp only [← Nat.le_sqrt]
  rw [Nat.prime_def_le_sqrt]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
  constructor
  · rintro ⟨h,g⟩
    exact ⟨h, fun t _ ht h0 => g (t+2) (by omega) ht (Nat.dvd_of_mod_eq_zero h0)⟩
  · rintro ⟨h,g⟩
    refine ⟨h, fun m hm hs hd => ?_⟩
    have hroot : n.sqrt < 31 := (Nat.sqrt_lt'.2 (by omega : n < 31 ^ 2))
    obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hm
    exact g t (by omega) (by omega) (by simpa [Nat.add_comm] using Nat.mod_eq_zero_of_dvd hd)


lemma assemble (p z : ℕ → ℕ) (hp0 : p 0 = 0) (hp941 : p 941 = 160)
    (pcStep : (List.range 941).all (fun i => p (i+1) == p i +
      (decide (2 ≤ i+1) && (List.range 30).all fun t =>
      decide ((t+2)*(t+2) ≤ i+1 → (i+1) % (t+2) ≠ 0)).toNat) = true)
    (valid : let f := fun n : ℕ => p n - p (n/2)
             let b := fun n : ℕ => f (z n)
             (List.range 941).all (fun i => decide (
               i ≤ z i ∧ z i ≤ 941 ∧ b i ≤ f i ∧ b i ≤ b (i+1) ∧
               p i / 7 + b (i/2) ≤ 68 ∧ p i / 7 + b (i/2) ≤ b i)) = true) :
    primeCounting 941 = 160 ∧ ∀ x : ℕ, x < 941 → ∃ z : ℕ, x/2 ≤ z ∧
    primeCounting x / 7 + halfCount z ≤ 68 ∧
    ∀ y : ℕ, x ≤ y → y < 941 → primeCounting x / 7 + halfCount z ≤ halfCount y := by
  let f : ℕ → ℕ := fun n => p n - p (n/2)
  let b : ℕ → ℕ := fun n => f (z n)
  let test : ℕ → Bool := fun n => decide (2 ≤ n) && (List.range 30).all fun t =>
    decide ((t+2)*(t+2) ≤ n → n % (t+2) ≠ 0)
  have cp (n : ℕ) (hn : n ≤ 941) : p n = primeCounting n := by
    induction n with
    | zero => exact hp0.trans (by decide)
    | succ n ih =>
      have step := List.all_eq_true.mp pcStep n (List.mem_range.mpr (by omega))
      have e : p (n+1) = p n + (test (n+1)).toNat := eq_of_beq step
      rw [e, ih (by omega)]
      change _ = Nat.count Nat.Prime ((n+1)+1)
      rw [Nat.count_succ]
      have ht : (n+1).Prime ↔ test (n+1) = true := trial _ hn
      by_cases hp : (n+1).Prime
      · rw [ht.mp hp, if_pos hp]; rfl
      · have hf : test (n+1) = false := Bool.eq_false_iff.mpr (fun he => hp (ht.mpr he))
        rw [hf, if_neg hp]; rfl
  have cf (n : ℕ) (hn : n ≤ 941) : f n = halfCount n := by
    change p n - p (n/2) = _
    rw [cp n hn, cp (n/2) (by omega)]; rfl
  have vals (i : ℕ) (hi : i < 941) := of_decide_eq_true (List.all_eq_true.mp valid i (List.mem_range.mpr hi))
  refine ⟨(cp 941 le_rfl).symm.trans hp941, ?_⟩
  intro x hx
  obtain ⟨hz,hz',_,_,_,_⟩ := vals (x/2) (by omega)
  obtain ⟨_,_,_,_,h68,hb⟩ := vals x hx
  refine ⟨z (x/2), hz, ?_, ?_⟩
  · rw [← cp x (by omega), ← cf _ hz']; exact h68
  · intro y hxy hy
    have hm : b x ≤ b y := by
      induction y,hxy using Nat.le_induction with
      | base => exact le_rfl
      | succ y h ih => exact (ih (by omega)).trans (vals y (by omega)).2.2.2.1
    rw [← cp _ (by omega), ← cf _ hz', ← cf y (by omega)]
    exact hb.trans (hm.trans (vals y hy).2.2.1)
end

section
open Nat OMA.S_oeis_a192820
/- Each digit in base 1024 stores a verified count or an index achieving a
suffix minimum. Trial division checks each increment, and all indices
and inequalities are independently verified before the tables are used. -/
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
lemma finite_certificate :
    primeCounting 941 = 160 ∧ ∀ x : ℕ, x < 941 → ∃ z : ℕ, x/2 ≤ z ∧
    primeCounting x / 7 + halfCount z ≤ 68 ∧
    ∀ y : ℕ, x ≤ y → y < 941 → primeCounting x / 7 + halfCount z ≤ halfCount y := by
  let p : ℕ → ℕ := fun i => ((788498466284064971489588969008650623508263727685438177820834981287945431331083857712152967914855180724926837635877712597373004734926470948518362044452785993234226128561612074267925185904449535407288423252070620343594033424232830753207250999357575988362343522549037630861559515672780665252089409184535329432246129140092961412964298790170738689582232249667538450683206553708797451708614926170109381798867532688853503789952464744891724475071299445879501449078517637326903117458801702392552188421035002458620532132352999535384113268246416797471972665154324207386549358974054254012078162586458381307580111125563165933983149509632628820967495003365294464812207892642117051708420388830362373214241134901276174112463828685573370525925730841583133210386332884730501972483563895907797315822777925660390909118402850751151544157104729018829160664354666885856097747460397688426476275853170859981935916369856295316030390469629376739462355283609667646100068667215094667375402409650934816225928447874523802394119411185142951579991607720307545727990150971621859348461193934995315503530443053964479283811346823877454206264948314431997201380831045475322087156105993407164170591224021218485493166993267957425251768728169152926881200603806737302276723773942540683561261007785777804433642156177565708843770561697242969757288622605309353620389598769610507036612511255702072031787360991132753943548533396424041177340805624546752076771847050012265228880808902583280856786599252505973648168266332396848878071713442932103928604736795047099482310501435173849296274399704262003764365593547882458236524400458140953868330171284754221051031385422048158104564308913658855617794750262115749434078092467324881147021137214714507035375723856464516288534003599051830232106943679344511674356357336519784556491005389463180141517416223488959608982404516432013735581980021502322847530405033592371613348228200260468481378511687672957763015866952682966055776607432525116904379761902657510792586323157502254991955949234220759751913978724884839850232183647038115479117501294206681826281662356840075363884671119950773994361719618073417951583887525413689596122291530923718659432900164593504104102301848528058572440157441926124886315265053278347674638073577763970012232577543474521660636210777999645924288850208813691043944007349732265654668577880782681138293689567831212344562097600789006385186435932556825698551447768741807167707771036636704461306482423057688745990578425198820632704791573712297190615570844709136174074713419188806460211111524458362577207960432027478798034704024427308650215549950095167414022250637985864942562101807853451870995474258223702476826180511429074293459609903094051170654273543584769039480702438206102418179049256539618595576862679987972708870446689901054900455233537635458433431199942967829727481696280902324821093398257296783692438384513005830527778816 : ℕ) >>> (10*i)) % 1024
  let z : ℕ → ℕ := fun i => ((4637380091837886231971107681958713666307746342632604213462296847159973892980971743471630887695587799573271527319926243782416696592071151770741501439019684803277440722933394458054064860035985609971993721028241853599900621510440921116179191561058411751492303126912618860875107410488408078770846363818867763453772695930300004914118716536081599091466478326571984876792922339092384901950300936537363791577135956752424762704577368995438184423984004270642169781365031969889239751145339523018314555958398292179527637578052032534060092039941350370754888174154131964702761207881990576244430955521443431106388643513252717229485930636477313262703567453590790367832433575980115571594267118881906626836380064206595517046174399827660375702499482425823961139142488858708211366791246675470508498628277178746847588035863143636328474147438492054665731421073859731428958733881151905656165946018395796652959090966163223098566475191042834388733990136006294891538509367992770408068324820079078284915892928586054762355794902050655460206410795306867272831461352618051046737246525793256493883249698447435312862825358918200445120363456349992071916561851071237622133330918728499591038467399124168925370099148561573634222556797200470335942721208538296049857535003060680024861262792370774350743868393711791538436676248113226197607171479711652412805425687196585663605839982321023239928599584262482005980474093840021784681344378749516538845702004849225207981657865686622613794663124485055273101927195724377193943879185548722842947656884892745429157032053761909025248328087243811106093917499401471621579618680620470291256960482387032211241519247218459035927976219259640316971327249455442371602651149509094342513897725885477223315232796933366783886922235119222274937664100277113994789444401195118318330258250605993672765538914176013516356548264262972891952813616630468401565504759427712452399470570468397112756870072790234229661361527455519147606128610582545421586961550349388607124390607496761791148394039289568507145416587339785864423661020565447804597449522684347084716046727149756313960759704858296692432061859560517064544715211990634653414323109779535260158661889908955748729180796744277067486033504531775259464163943167377936902112695344737757893774320873378349976681606888251550044652259932052969370789325766923582788098615306522449447732118539080688144296859246411613726190350670561192837716975088842334454125755892178428932929355757715949275509831968247224134371994746353800920546904678703180359947089588841503326301996860075310058828675667158637037786691130529179350539633467269846177797175071451103095873285488062880785288639315528752572888436199603049758493359340899972091952841956403138005457409532126049735298032629134193782476792808226040392013787421446849294408495283550882823069828244348211062813813291563251753461303952735297592134879671003597500318720 : ℕ) >>> (10*i)) % 1024
  exact assemble p z (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end

section
open Nat Filter OMA.S_oeis_a192820
open scoped Classical

lemma split_window (x : ℕ) :
    ((Finset.Ioc 0 (x/2)).filter IsRamanujanPrime).card + ramCount x =
    ((Finset.Ioc 0 x).filter IsRamanujanPrime).card := by
  unfold ramCount
  have d : Disjoint ((Finset.Ioc 0 (x/2)).filter IsRamanujanPrime)
      ((Finset.Ioc (x/2) x).filter IsRamanujanPrime) := by
    rw [Finset.disjoint_left]
    intro y h g
    have s := (Finset.mem_Ioc.mp (Finset.mem_filter.mp h).1).2
    have t := (Finset.mem_Ioc.mp (Finset.mem_filter.mp g).1).1
    omega
  rw [← Finset.card_union_of_disjoint d, ← Finset.filter_union,
    Finset.Ioc_union_Ioc_eq_Ioc (Nat.zero_le _) (Nat.div_le_self _ _)]

lemma window (h₁ : H1) (h₂ : H2) (x : ℕ) : primeCounting x / 7 ≤ ramCount x := by
  have hu := grows h₁
  have sp := split_window x
  have hupp (y : ℕ) (hy : 941 ≤ y) : 3*primeCounting y ≤ 7*halfCount y := by
    have h := h₁ y hy
    unfold halfCount
    omega
  by_cases hx : 941 ≤ x
  · obtain ⟨⟨z,hz,he⟩,_⟩ := prefix_eq_tail_min hu x
    have q := hupp z (hx.trans hz)
    have p := monotone_primeCounting hz
    have lo := prefix_le hu (x/2) (x/2) le_rfl
    have r := h₁ x hx
    have s := h₂ (x/2) (by omega)
    unfold halfCount at lo
    omega
  · obtain ⟨z,hz,cap,hsmall⟩ := finite_certificate.2 x (by omega)
    have ub := prefix_le hu (x/2) z hz
    have lb := prefix_ge hu x (primeCounting x/7 + halfCount z) (by
      intro y hy
      by_cases h : y < 941
      · exact hsmall y hy h
      · have hp := monotone_primeCounting (by omega : 941 ≤ y)
        rw [finite_certificate.1] at hp
        have ht := hupp y (by omega)
        omega)
    omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a192820.main := by
  intro h₁ h₂ n _
  obtain ⟨b,hb⟩ := Nat.surjective_primeCounting (7*n)
  have good : b ∈ Thresholds n := by
    intro y hy
    have hm := monotone_primeCounting hy
    have hw := window h₁ h₂ y
    omega
  exact ⟨sInf (Thresholds n), ⟨Nat.sInf_mem ⟨b,good⟩,fun _ h => Nat.sInf_le h⟩,
    (monotone_primeCounting (Nat.sInf_le good)).trans hb.le⟩
end

end OMA.R_oeis_a192820_R1
