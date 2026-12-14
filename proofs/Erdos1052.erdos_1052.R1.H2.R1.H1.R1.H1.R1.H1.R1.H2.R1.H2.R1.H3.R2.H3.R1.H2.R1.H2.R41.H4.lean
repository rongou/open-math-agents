import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R2_H3_R1_H2_R1_H2_R41

-- Reuses the stronger step_proof from https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H3.R1.H2.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.lean
-- Adapted to Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H3.R2.H3.R1.H2.R1.H2.R41.H4; the extra sieve hypotheses are unnecessary.

-- Derived from the merged proof of Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R3.H3 for descendant step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H3.R1.H2.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.

/-!
Proof of `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R3.H3`:
no unitary perfect number has unique odd prime square factor `3`, `v_3(n) = 7`, and
`padicValNat 2 n % 16 = 8` with `padicValNat 2 n >= 64`.

Both `547 | 1 + 3 ^ 7` (forcing `137`, `23`) and `257 | 2 ^ a + 1` (forcing `43`, `11`)
are closed simple primes of `n`, leaving zero open primes at the root and spending four
of the seven available factors of `3`. The kernel-checked refutation uses jump-floor
advancement, an exact Mersenne-prime tail bound below `2 ^ 61 - 1`, per-open-prime
subset-product least-child bounds, a single-GCD divisor compositeness oracle, and an
untrusted per-chunk decision bitstream.
-/

namespace OMA.P_Erdos1052_z3_e7_r3_h3

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts path_bound tail_bound exists_child two_mul_le B_step B_anti
  B_nonneg one_add_le_B kernel_balance_one two_pow_of_no_odd_prime prime_dvd_prime_pow)

-- Section 1. Kernel-evaluated arithmetic, compositeness oracle, and search.

def ALL_PRIMES : ℕ := 18863868445867092483124269217611975114348979763938352731328971155750265658612102955913176995429155885679978615656869652908718129823398703207013198002518305722085808614640559355460104576267708192127786935091435564124775252534954511959719382795496519047881151738250562047931307805184271624734276082882224802025638880918312383155134553603670031580356811423336702300435849984435437111592629192143048254632572528958827471677691696959091519055826153294529284277918887938607769591050542664306715204827647422819067944696934211091142816695778066140071000757432301688358595132336364008391388101654998868239708922108541594597763749681723073765911064445683928437874821324271169020033961881658261310308083498137964660801053513604329535596071601543915688953201954554018195966880811391320405348950188323972284570534784556788326592443763537099175179934602914721397021383688129570586826449003970856854577963826406239903477795827500252679931816207087910789987010585857210620064841545829187840301610609234190480758302259048487766038799096308669998685569559766961191334250984050491984638776838550348663753000861851537757696975138242587056216517475597889818749935591114518319582933911680881887728110500505319982498618409592655090361356222736901900198527642335265354798263132584349782075766601351772269969815297736968774781988506099152345991043187703544276509887562002656494807295952503855100586242391428098803320123636699314905281575575896915111241403091297810230696539747448849492590372952962827847083540169855745082245111760873959579117025232540525344541749295956700704222473616023932151391731150156140718548508203796419243903062501044886747231297089191982017419706860574938195790466764145295756082147709607808758834034988468233922763272567311069639983153442885967936452993091301124476339092330435046856389337475398481943295788849010039370668334973803471426915015940091961596955519236695790604467064172204209848875309762227038566364535043008488294890666928992505254185416249890640996536604172308355910395358606864626411135746407640880838420387262500087512307932608876749998970581431875330858170008992759315131317524582816210729052544524533055996503709294900994198478650715874980724976741954101605293627872057712762734644737186382581262872366061072804028913485991437220833248449846009193324853250684855094882132394734574735114941386424107449977035336570373845829828185327145548557989303835718583610072740582500427393757613303408226594643093171147983921817768428607084459231607069299024071498531302204990706456245780825693835400028715766563335388604719608396470132692727852212875208589839139440668516188775409676259864489722099987792976424673901763649673310467561789446349917892546547514292798257987626664562840368691603759978598392552150453098416152781566230850557930644246749250400833126265601020753170843487702329589278230156945502905186020343755022262010601777251762882516905761008788675441126708516105237263684362824849914509896285060412147452246940036343061030482694545905605068328956212366961952028026617477661826821101633587948779342216974583255329252169581631567098685154431479931115965913964549928102327432548205085301933548091251817455501936636621669812563898785585664929560845036923655981676415890716139029361028874849176040103428076471298495613006773139829115653202371781106377941963090626402750708028142727763256858852140470026850605612045026987244928038382344937046900526421417568506571396318168424015515326933992651022812542685547834140896322280420774635147607873299421202489129849978723835730947277917869295856428498874865283121078031822467312839829490176796042548057082060497302461997985900255162701106766648557203863269775838048047542612422450284380436916695365454952616396882190099963191320918598388557538677411584478195457221787974205133003679108248174106906153237845255193719949984806659199439907588331690837015294411975371869899784643170261033164641219398936128795774022788724984540614769785381046845904232920651297769433217692532022785831959366083354697973203181193146833787850214039872046167747206860732779782005038778281409984127395658294607004334322701293252667881299194692040023642057600899794355895318062210819544403021900762524820449321990982952701059324273507543741138800269049984802684308626321640640116166722060750172605641095997256136349997656302730351631472421815444121497765426132020635251487484832149501443620972298578739210868615668363557548372735469933653124883740703687388672870719652350377570225810033695501459618757862224070603107579833287274631224220224289942640282169550935385653905536430277862603384096936540132191200132896644873509366270535442118287460371359323138095404958830102542563800244351751297723070765686820885262211566131713205320955514074797722779748970666382684550097765297153488881673372559721811281383167187895839081927379281459654038281426881258531187331708848893986953113452470397102459852760071442770807081876617904468123443884678238718866864675532939913944012191361965046160134230452104990981291812376119902392210501198400740055263628955240641252876449857721876661371907581202627091446390502573289056630100211401882702584509210045729478874930103284552570875079055145717299500650438972083135182614520639359069072236370161533115537298774953931557980847981949813431771413217375901460544159571568607559363499822879131776278369662288844602923567490733727614889898517415460312220832946632271649784223768431842195487049360266696754689308908016200354124182040196018220172321028614020775632471308977453983132058278741484363691367900381012265696661173648140215258284901503119606937976277632940139473541075790418782913819193281173628775099017626211194429915437270792706142828496699412082447778688895120537055676392109661601923984536151296213486266540511564452052504267190261810597322526254959028757535864396487771121076984160611668046554134182437436227626584014524419507796306930536597775895484362667133630571566539777709120647200621188395231085340606654234525143027475358786169840843749176810322095138450469350144955332351773742730337678719791943151607815293434230986639007270034092758276102655788025208050955643167496022123840321880481228047789927243970844328893803908284551744291703189036455987177117567537949362722915205177251484061682045769557105231577877302538851805760144375540640498362807210141087854458338056691289623486014448149026882115438920970908633122120930370759869541469775846529211833680410675930403827883810838402633300658341082336991624387213211197643453494354921262368135129269458112117388809749934323317445718883122206778394956041793136440926154606478560600239144103811184625494394853485973475580539889177004703116341406308050913816283474634481992652054574825222546447825798347852433666177713621761115645991247825219895205929577454111328095877533798823828563595854001975354823478664219424794408393336006798622893012095688385710060347173730974689713254379782708854738612518853187894849297555740261838971741067320126151651610878036340279379073105907783692760716809429520596440307251559782114991385322604317701122664209523194252436123730873057206674590357581436546848047197847966588113013947995450072965862469218493255829272909152965837488349161772435487041581972634186756975967285572856030822150919924804627386042250203951246280016891131666507886470930183999776683737063683055335148870508934814726200037942502695881275090458902198955237132520057630890924296703466042973816694861992144974281441550891106386365245075536167928857765170142621681038134549607617005668008959924131548356111935765706385503643860630260236147100626757540094620925937714978322971506688544926587984045671054703619807819197742702317510076772723832077280496305264542603381567467209609266525940925980121716146459152014957650527430227623156690319228959645311781717091462163753566974741833085275856415192731022127528128440073218370014969201215233206267659408236866201038856297079535386617324389825152300047092674319368777323275624024285876369565324631028119915006309871890365478281688362106688474227597297487272588659413109110895119425154314869587212448294856138080921826022667368551619895085894602621352932848365608905115745109570720248789403197909866432835814997309287868726570388075759210053746220057363590180061951389673986544865992768215362754105892991147719745800070355721229793152526941120082383334815887217618069843554785455704311208409822485937716459131009402573794189470160185817740535532933040314614887643201438847443579405273428635307053362306458819293019679715845313516058578385706841712963873971156239799168806766595687319122358018647644283475448976833758466371163854751727618392330122779585734431834628503299718235028540559485136913636163258838484197092407145681908704540942381067977578539946261018875671235367685935261246733934878438579041831298284417386339962598538988529507426972866296622395398453367318202958708272764315545599557031683166313075925595248751041113514534573752055356445606482834495679255264392014692423851496123204545989599387737493040263446902123383063722727392263194876681899328650876344343622298126815255040406117749899735262833301194573588747882068725501032890397391141194353676015797643472911272331334687814945421721303510195285996393871247240985639082894152469585237136884966304567710833427891443517854292042604876695088653486584374876687696950473726637199852543475656858689345316623455748806661037813072171239153967466135670669644715366358905944220390822704061471852488686620188968981560787085686906139911205950951821427801396389232860910030977953551624857668598626282772309853478593215005793972852585476935288554667427905755492492833924788553699229021059465527177253493627795916084385976457285742082261106127178068074837642369662877663016072778529034709595976123441158641741237525495024411691559072583787545291130770637010701132514595581281643275246011421028779474740687596499104554792949502844246826787923923312783410914733435548622290362308777494659221638403852311116547100160080406332010369215659960042264153587602471307124800678988299180035681072954772531529109163785376357428103915981716904739699521767568840626527921305548893576475174567408452674193490334798538306889291423746825426249966504126731837497470604169611681886792161383664085444795476670213525649876468735791136030938122030731441049679475155186713665843115353773069109839594541536242150818032086383805215216041641011488698943805685776656759516888114753839344926249617287692702375158721638239323095456960671376148383301810504001724287156123655897262803383255034642529959201822957077439056714013962115710358138394732790340294942937019191525793912966509445216323074028408386254197559179315854876100740747911941265496246781948476720732457148744029198685927630464461457125004967083037881047139000010588932357043273191746389741599930995191352416463918406340788016472694984826377402460256774550991217865883601082813869898723361992775081936935504729877871381890138559623327552002101907843053802918470076993617790120477856880733528881892537496496023418018809224131351540657188897832230464363906754874132903409365677291657781998938217331205833023604527774826417090491119438266267553057652954849100679374518956513000839115538167298466191604668890559769555864146579881793255246330722098396812742329391306883215897269009687706805119069799314299181267566392966541697861027860770106050176794388243593565
def MASK0 : ℕ := 19908016586021407179337289946840402632328317590507773300173168952246092230402291854468359633589080291026970523112514975219445697644435877801355004220967260238878986434075125706058215677794952005938580522790747594919893644193390990288183770228779022012969285698404816138701933028925001158707105655338501861535980795454383595099645017979237276398631598123651646044552496023925051223141433481613289618807732668493672019871682696931778695482561383906891009665757477736131564000489631381399991582299572270510270603220715028645697902291808173327711439372188368271490730571425118431331317149668025636155036099567615676798398818725175951970645484806691567606956949360372294326522314553078279300446315262730254837016376441023
def MASK1 : ℕ := 2120567257010695593904451944449495447632033721727432205559394160400358095740454892545576190365171328220588339411536899689795586161379025714392773832430350979743001459960765883222523724659347865077926506310714918029870188243579205537207229496474949860643745042930330583896832455997195942360312143197435
def MASK2 : ℕ := 31305955416511940522848899718012745599345659956326409762780118754871362121161751579549608617897361194826033417521054913947285924539690540665948069161894870105
def MASK3 : ℕ := 39062167450300862422779241667908869004188697084899631337951728277395945
def MASK4 : ℕ := 1134766132087665374418811114027440454609
def MASK5 : ℕ := 2069089703669
def MASK6 : ℕ := 541
def BASE_NUM : ℕ := 10090369008319124734499
def BASE_DEN : ℕ := 20171514644601394692096
def BIG : ℕ := 340282366920938463463374607431768211456

def compCol (v : ℕ) : Bool := cond (let g := Nat.gcd v MASK0; and (Nat.blt 1 g) (Nat.blt g v)) true (cond (let g := Nat.gcd v MASK1; and (Nat.blt 1 g) (Nat.blt g v)) true (cond (let g := Nat.gcd v MASK2; and (Nat.blt 1 g) (Nat.blt g v)) true (cond (let g := Nat.gcd v MASK3; and (Nat.blt 1 g) (Nat.blt g v)) true (cond (let g := Nat.gcd v MASK4; and (Nat.blt 1 g) (Nat.blt g v)) true (cond (let g := Nat.gcd v MASK5; and (Nat.blt 1 g) (Nat.blt g v)) true (cond (let g := Nat.gcd v MASK6; and (Nat.blt 1 g) (Nat.blt g v)) true (false)))))))

def comp (v : ℕ) : Bool :=
  let g := Nat.gcd v ALL_PRIMES
  cond (Nat.blt 1 g) (cond (Nat.blt g v) true (compCol v)) false

def maxN (a b : ℕ) : ℕ := cond (Nat.ble a b) b a
def minN (a b : ℕ) : ℕ := cond (Nat.ble a b) a b

def stepPow (n s p : ℕ) : ℕ := cond (Nat.ble (Nat.mul p s) n) (Nat.mul p s) p

def pow2Le (n : ℕ) : ℕ :=
  stepPow n 2 (stepPow n 4 (stepPow n 16 (stepPow n 256
    (stepPow n 65536 (stepPow n 4294967296 (stepPow n 18446744073709551616 1))))))

def memB (v : ℕ) : List ℕ → Bool
  | [] => false
  | x :: t => or (Nat.beq v x) (memB v t)

def dead (F : List ℕ) (v : ℕ) : Bool :=
  or (Nat.beq v 3) (or (memB v F) (comp v))

def insertOrd (v : ℕ) : List ℕ → List ℕ
  | [] => [v]
  | a :: t =>
    cond (Nat.blt v a) (v :: a :: t)
      (cond (Nat.beq v a) (a :: t) (a :: insertOrd v t))

def stepP (N cw pc pw : ℕ) : ℕ :=
  cond (Nat.ble (Nat.mul (Nat.div pw pc) cw) (Nat.mul 2 N)) (Nat.div pw pc) (Nat.div (Nat.div pw pc) 2)

def gen (N : ℕ) (F : List ℕ) : List (ℕ × ℕ) → ℕ → ℕ → List ℕ → List ℕ
  | [], w, pw, acc =>
    let t := Nat.mul pw w
    cond (and (Nat.blt N t) (Nat.blt t (Nat.mul 2 N)))
      (let v := Nat.sub t 1
       cond (dead F v) acc (insertOrd v acc))
      acc
  | e :: t, w, pw, acc =>
    cond (Nat.ble (Nat.mul e.1 w) N)
      (gen N F t (Nat.mul e.1 w) (stepP N (Nat.mul e.1 w) e.2 pw) (gen N F t w pw acc))
      (gen N F t w pw acc)

def genZ (N : ℕ) (F : List ℕ) (OQ : List (ℕ × ℕ)) (S : ℕ) : ℕ → ℕ → ℕ → List ℕ → List ℕ
  | 0, _, _, acc => acc
  | Nat.succ k, w, pw, acc =>
    cond (and (Nat.ble w N) (not (Nat.beq (Nat.mod (Nat.mul w S) 6561) 0)))
      (genZ N F OQ S k (Nat.mul 3 w) (stepP N (Nat.mul 3 w) 2 pw) (gen N F OQ w pw acc))
      acc

def isClosed (y : ℕ) : Bool := or (Nat.beq y 547) (Nat.beq y 257)

def keepO (y1 : ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => []
  | e :: t => cond (Nat.beq (Nat.mod y1 e.1) 0) (keepO y1 t) (e :: keepO y1 t)

def consO (y PN : ℕ) (OQ : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  cond (isClosed y) OQ ((y, cond (Nat.ble (Nat.mul 2 PN) y) (Nat.mul 2 PN) PN) :: OQ)

def keepGe (N : ℕ) : List ℕ → List ℕ
  | [] => []
  | x :: t => cond (Nat.ble N x) (x :: keepGe N t) (keepGe N t)

def upOkA (Pi S : ℕ) : Bool := Nat.ble (Nat.mul 4374 Pi) (Nat.mul 2188 S)

def jumpFloor (S Pi : ℕ) : ℕ :=
  Nat.add (Nat.div (Nat.mul 2188 S) (Nat.sub (Nat.mul 4374 Pi) (Nat.mul 2188 S))) 1

def ledgerLeftA (S : ℕ) : ℕ :=
  cond (Nat.beq (Nat.mod S 2187) 0) 0
    (cond (Nat.beq (Nat.mod S 729) 0) 1
      (cond (Nat.beq (Nat.mod S 243) 0) 2
        (cond (Nat.beq (Nat.mod S 81) 0) 3
          (cond (Nat.beq (Nat.mod S 27) 0) 4
            (cond (Nat.beq (Nat.mod S 9) 0) 5
              (cond (Nat.beq (Nat.mod S 3) 0) 6 7))))))

def mersenneTail (N : ℕ) : ℕ × ℕ :=
  cond (Nat.ble N 7) (178405961588244985132285746181186892047843328, 123449163658691859464627136201369167223334125) (cond (Nat.ble N 31) (44601490397061246283071436545296723011960832, 41149721219563953154875712067123055741111375) (cond (Nat.ble N 127) (2787593149816327892691964784081045188247552, 2743314747970930210325047471141537049407425) (cond (Nat.ble N 8191) (43556142965880123323311949751266331066368, 43544678539221114449603928113357730942975) (cond (Nat.ble N 131071) (10633823966279326983230456482242756608, 10633621132898929047522326767608725505) (cond (Nat.ble N 524287) (162259276829213363391578010288128, 162258657708078569428890314604543) (cond (Nat.ble N 2147483647) (618970019642690137449562112, 618970019066229384072396801) (cond (Nat.ble N 2305843009213693951) (576460752303423488, 576460752303423487) ((Nat.succ N, Nat.sub N 3)))))))))

def advLim (N : ℕ) (F : List ℕ) (best : ℕ) : ℕ → ℕ → ℕ
  | 0, t => minN best (Nat.sub t 1)
  | Nat.succ k, t =>
    let v := Nat.sub t 1
    cond (Nat.ble best v) best
      (cond (or (Nat.blt v N) (or (memB v F) (comp v)))
        (advLim N F best k (Nat.mul 2 t)) v)

def dfsAsc (N : ℕ) (F : List ℕ) (kadv : ℕ) : List (ℕ × ℕ) → ℕ → ℕ → ℕ → ℕ
  | [], _, _, best => best
  | e :: t, d, pw, best =>
    let nd := Nat.mul e.1 d
    cond (Nat.ble best (Nat.sub (Nat.mul 2 nd) 1)) best
      (let npw := cond (Nat.ble nd N) (stepP N nd e.2 pw) 2
       let b1 := advLim N F best kadv (Nat.mul npw nd)
       let b2 := dfsAsc N F kadv t nd npw b1
       dfsAsc N F kadv t d pw b2)

def minChildJ (N : ℕ) (F : List ℕ) (kadv : ℕ) (gtAsc : List (ℕ × ℕ)) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, best => best
  | Nat.succ rem, w, pw, best =>
    cond (Nat.ble best (Nat.sub (Nat.mul 2 w) 1)) best
      (let b0 := advLim N F best kadv (Nat.mul pw w)
       let b1 := dfsAsc N F kadv gtAsc w pw b0
       let w3 := Nat.mul 3 w
       let pw3 := cond (Nat.ble w3 N) (stepP N w3 2 pw) 2
       minChildJ N F kadv gtAsc rem w3 pw3 b1)

def minChildRoot (N PN led kadv : ℕ) (F : List ℕ) (e : ℕ × ℕ) (gtAsc : List (ℕ × ℕ)) : ℕ :=
  let pw0 := cond (Nat.ble e.1 N) (stepP N e.1 e.2 (Nat.mul 2 PN)) 2
  let lim := Nat.sub (Nat.mul (Nat.mul 2 e.1) N) 1
  maxN N (minChildJ N F kadv gtAsc (Nat.succ led) e.1 pw0 lim)

def minP23J (N : ℕ) (F : List ℕ) (kadv : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, best => best
  | Nat.succ rem, w, pw, best =>
    let b1 := advLim N F best kadv (Nat.mul pw w)
    let w3 := Nat.mul 3 w
    let pw3 := cond (Nat.ble w3 N) (stepP N w3 2 pw) 2
    minP23J N F kadv rem w3 pw3 b1

def minP23 (N PN led kadv : ℕ) (F : List ℕ) : ℕ :=
  let pw0 := cond (Nat.ble 3 N) (stepP N 3 2 (Nat.mul 2 PN)) 2
  maxN N (minP23J N F kadv led 3 pw0 BIG)

def mulOpens (N PN led kadv : ℕ) (F : List ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ) → ℕ → ℕ → Bool
  | [], _, num, den =>
    cond (Nat.beq led 0)
      (Nat.blt num den)
      (let q := minP23 N PN led kadv F
       Nat.blt (Nat.mul num (Nat.pow (Nat.succ q) led))
         (Nat.mul den (Nat.pow (Nat.sub q 1) led)))
  | e :: t, prevAsc, num, den =>
    let mc := minChildRoot N PN led kadv F e prevAsc
    mulOpens N PN led kadv F t (e :: prevAsc) (Nat.mul num (Nat.succ mc)) (Nat.mul den (Nat.sub mc 1))

def lowOkMode (mode : ℕ) (F : List ℕ) (OQ : List (ℕ × ℕ)) (S Pi N PN : ℕ) : Bool :=
  cond (Nat.blt N 5) false
    (let led := ledgerLeftA S
     let kadv := cond (Nat.beq mode 0) 1 (cond (Nat.beq mode 1) 2 (cond (Nat.beq mode 2) 4 6))
     match mersenneTail N with
     | (mt1, mt2) =>
       mulOpens N PN led kadv F OQ [] (Nat.mul (Nat.mul BASE_NUM S) mt1) (Nat.mul (Nat.mul BASE_DEN Pi) mt2))

def eqL : List ℕ → List ℕ → Bool
  | [], [] => true
  | a :: s, b :: t => and (Nat.beq a b) (eqL s t)
  | _, _ => false

def eqP : List (ℕ × ℕ) → List (ℕ × ℕ) → Bool
  | [], [] => true
  | a :: s, b :: t => and (Nat.beq a.1 b.1) (and (Nat.beq a.2 b.2) (eqP s t))
  | _, _ => false

abbrev Hole := ℕ × ℕ × ℕ × List ℕ × List (ℕ × ℕ)

def isHole : List Hole → ℕ → ℕ → ℕ → List ℕ → List (ℕ × ℕ) → Bool
  | [], _, _, _, _, _ => false
  | h :: t, Pi, N, S, F, OQ =>
    or (and (Nat.beq h.1 Pi) (and (Nat.beq h.2.1 N) (and (Nat.beq h.2.2.1 S)
        (and (eqL h.2.2.2.1 F) (eqP h.2.2.2.2 OQ)))))
      (isHole t Pi N S F OQ)

def search (holes : List Hole) :
    ℕ → ℕ → ℕ → ℕ → List ℕ → List (ℕ × ℕ) → ℕ → ℕ → Option (List ℕ) → ℕ → Option ℕ
  | 0, _, _, _, _, _, _, _, _, _ => none
  | Nat.succ f, N, _, _, F, OQ, S, Pi, none, h =>
    cond (upOkA Pi S) (some h)
      (let N1 := maxN N (jumpFloor S Pi)
       let F1 := keepGe N1 F
       cond (isHole holes Pi N1 S F1 OQ) (some h)
         (cond (Nat.blt N1 18446744073709551616)
           (let PN1 := pow2Le N1
            cond (Nat.beq (Nat.mod h 2) 1)
              (cond (lowOkMode (Nat.mod (Nat.div h 2) 4) F1 OQ S Pi N1 PN1) (some (Nat.div h 8)) none)
              (let W1 := Nat.sub (Nat.mul 2 N1) 1
               let l := genZ N1 F1 OQ S 8 1 (Nat.mul 2 PN1) []
               search holes f N1 PN1 W1 F1 OQ S Pi (some l) (Nat.div h 2)))
           none))
  | Nat.succ f, _, _, W, F, OQ, S, Pi, some [], h =>
    search holes f W 1 W (keepGe W F) OQ S Pi none h
  | Nat.succ f, _, PN, W, F, OQ, S, Pi, some (y :: r), h =>
    let PNy := cond (Nat.ble (Nat.mul 2 PN) y) (Nat.mul 2 PN) PN
    cond (Nat.beq (Nat.mod h 2) 1)
      (cond (lowOkMode (Nat.mod (Nat.div h 2) 4) F OQ S Pi y PNy) (some (Nat.div h 8)) none)
      (match search holes f (Nat.succ y) 1 (Nat.succ y) (keepGe (Nat.succ y) F)
          (consO y PN (keepO (Nat.succ y) OQ)) (Nat.mul (Nat.succ y) S) (Nat.mul y Pi) none (Nat.div h 2) with
       | none => none
       | some h2 => search holes f (Nat.succ y) PN W (keepGe (Nat.succ y) F) OQ S Pi (some r) h2)

-- Section 2. Basic boolean and arithmetic bridge lemmas.

theorem beq_false_iff {a b : ℕ} : Nat.beq a b = false ↔ a ≠ b := by
  constructor
  · intro h he
    rw [he, Nat.beq_refl] at h
    exact absurd h (by simp)
  · intro h
    cases hb : Nat.beq a b
    · rfl
    · exact absurd (Nat.eq_of_beq_eq_true hb) h

theorem ble_false {a b : ℕ} : Nat.ble a b = false ↔ b < a := by
  constructor
  · intro h
    by_contra hlt
    rw [Nat.ble_eq_true_of_le (not_lt.mp hlt)] at h
    exact absurd h (by simp)
  · intro h
    cases hb : Nat.ble a b
    · rfl
    · exact absurd (Nat.le_of_ble_eq_true hb) (not_le.mpr h)

theorem blt_false {a b : ℕ} : Nat.blt a b = false ↔ b ≤ a := by
  constructor
  · intro h
    by_contra hlt
    have h2 : Nat.blt a b = true := by
      rw [Nat.blt_eq]
      exact not_le.mp hlt
    rw [h2] at h
    exact absurd h (by simp)
  · intro h
    cases hb : Nat.blt a b
    · rfl
    · rw [Nat.blt_eq] at hb
      exact absurd hb (not_lt.mpr h)

theorem maxN_eq (a b : ℕ) : maxN a b = max a b := by
  unfold maxN
  cases hb : Nat.ble a b
  · rw [cond_false, max_eq_left (le_of_lt (ble_false.mp hb))]
  · rw [cond_true, max_eq_right (Nat.le_of_ble_eq_true hb)]

theorem minN_eq (a b : ℕ) : minN a b = min a b := by
  unfold minN
  cases hb : Nat.ble a b
  · rw [cond_false, min_eq_right (le_of_lt (ble_false.mp hb))]
  · rw [cond_true, min_eq_left (Nat.le_of_ble_eq_true hb)]

theorem stepP_eq (N cw pc pw : ℕ) :
    stepP N cw pc pw = cond (Nat.ble (pw / pc * cw) (2 * N)) (pw / pc) (pw / pc / 2) := rfl

theorem memB_iff (v : ℕ) : ∀ l : List ℕ, memB v l = true ↔ v ∈ l
  | [] => by simp [memB]
  | x :: t => by
    have h0 : memB v (x :: t) = (Nat.beq v x || memB v t) := rfl
    rw [h0, Bool.or_eq_true, memB_iff v t, List.mem_cons]
    constructor
    · rintro (h | h)
      · exact Or.inl (Nat.eq_of_beq_eq_true h)
      · exact Or.inr h
    · rintro (h | h)
      · exact Or.inl (h ▸ Nat.beq_refl v)
      · exact Or.inr h

theorem mem_keepO (y1 : ℕ) : ∀ (t : List (ℕ × ℕ)) (e : ℕ × ℕ), e ∈ keepO y1 t ↔ e ∈ t ∧ ¬ e.1 ∣ y1
  | [], e => by
    have h0 : keepO y1 [] = [] := rfl
    rw [h0]; simp
  | a :: t, e => by
    have h0 : keepO y1 (a :: t) = cond (Nat.beq (y1 % a.1) 0) (keepO y1 t) (a :: keepO y1 t) := rfl
    rw [h0]
    cases hd : Nat.beq (y1 % a.1) 0
    · have hna : ¬ a.1 ∣ y1 := fun hdv => beq_false_iff.mp hd (Nat.mod_eq_zero_of_dvd hdv)
      rw [cond_false, List.mem_cons, List.mem_cons, mem_keepO y1 t e]
      constructor
      · rintro (rfl | h)
        · exact ⟨Or.inl rfl, hna⟩
        · exact ⟨Or.inr h.1, h.2⟩
      · rintro ⟨rfl | h, h2⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨h, h2⟩
    · have ha : a.1 ∣ y1 := Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true hd)
      rw [cond_true, List.mem_cons, mem_keepO y1 t e]
      constructor
      · rintro ⟨h, h2⟩; exact ⟨Or.inr h, h2⟩
      · rintro ⟨rfl | h, h2⟩
        · exact absurd ha h2
        · exact ⟨h, h2⟩

theorem keepO_sublist (y1 : ℕ) : ∀ t : List (ℕ × ℕ), (keepO y1 t).Sublist t
  | [] => List.Sublist.slnil
  | a :: t => by
    have h0 : keepO y1 (a :: t) = cond (Nat.beq (y1 % a.1) 0) (keepO y1 t) (a :: keepO y1 t) := rfl
    rw [h0]
    cases Nat.beq (y1 % a.1) 0
    · exact List.Sublist.cons_cons a (keepO_sublist y1 t)
    · exact List.Sublist.cons a (keepO_sublist y1 t)

theorem mem_keepGe (N : ℕ) : ∀ (t : List ℕ) (x : ℕ), x ∈ keepGe N t ↔ x ∈ t ∧ N ≤ x
  | [], x => by
    have h0 : keepGe N [] = [] := rfl
    rw [h0]; simp
  | a :: t, x => by
    have h0 : keepGe N (a :: t) = cond (Nat.ble N a) (a :: keepGe N t) (keepGe N t) := rfl
    rw [h0]
    cases hd : Nat.ble N a
    · have hna : ¬ N ≤ a := not_le.mpr (ble_false.mp hd)
      rw [cond_false, List.mem_cons, mem_keepGe N t x]
      constructor
      · rintro ⟨h, h2⟩; exact ⟨Or.inr h, h2⟩
      · rintro ⟨rfl | h, h2⟩
        · exact absurd h2 hna
        · exact ⟨h, h2⟩
    · have ha : N ≤ a := Nat.le_of_ble_eq_true hd
      rw [cond_true, List.mem_cons, List.mem_cons, mem_keepGe N t x]
      constructor
      · rintro (rfl | h)
        · exact ⟨Or.inl rfl, ha⟩
        · exact ⟨Or.inr h.1, h.2⟩
      · rintro ⟨rfl | h, h2⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨h, h2⟩

theorem eqL_eq : ∀ (s t : List ℕ), eqL s t = true → s = t
  | [], [], _ => rfl
  | [], b :: t, h => by
    have h0 : eqL [] (b :: t) = false := rfl
    rw [h0] at h; exact absurd h (by simp)
  | a :: s, [], h => by
    have h0 : eqL (a :: s) [] = false := rfl
    rw [h0] at h; exact absurd h (by simp)
  | a :: s, b :: t, h => by
    have h0 : eqL (a :: s) (b :: t) = (Nat.beq a b && eqL s t) := rfl
    rw [h0, Bool.and_eq_true] at h
    rw [Nat.eq_of_beq_eq_true h.1, eqL_eq s t h.2]

theorem eqP_eq : ∀ (s t : List (ℕ × ℕ)), eqP s t = true → s = t
  | [], [], _ => rfl
  | [], b :: t, h => by
    have h0 : eqP [] (b :: t) = false := rfl
    rw [h0] at h; exact absurd h (by simp)
  | a :: s, [], h => by
    have h0 : eqP (a :: s) [] = false := rfl
    rw [h0] at h; exact absurd h (by simp)
  | (a1, a2) :: s, (b1, b2) :: t, h => by
    have h0 : eqP ((a1, a2) :: s) ((b1, b2) :: t) = (Nat.beq a1 b1 && (Nat.beq a2 b2 && eqP s t)) := rfl
    rw [h0, Bool.and_eq_true, Bool.and_eq_true] at h
    rw [Nat.eq_of_beq_eq_true h.1, Nat.eq_of_beq_eq_true h.2.1, eqP_eq s t h.2.2]

theorem isHole_mem : ∀ (hs : List Hole) (Pi N S : ℕ) (F : List ℕ) (OQ : List (ℕ × ℕ)),
    isHole hs Pi N S F OQ = true → (Pi, N, S, F, OQ) ∈ hs
  | [], Pi, N, S, F, OQ, h => by
    have h0 : isHole [] Pi N S F OQ = false := rfl
    rw [h0] at h; exact absurd h (by simp)
  | (a1, a2, a3, a4, a5) :: t, Pi, N, S, F, OQ, h => by
    have h0 : isHole ((a1, a2, a3, a4, a5) :: t) Pi N S F OQ =
        ((Nat.beq a1 Pi && (Nat.beq a2 N && (Nat.beq a3 S && (eqL a4 F && eqP a5 OQ)))) ||
          isHole t Pi N S F OQ) := rfl
    rw [h0, Bool.or_eq_true] at h
    rcases h with h | h
    · simp only [Bool.and_eq_true] at h
      obtain ⟨h1, h2, h3, h4, h5⟩ := h
      rw [Nat.eq_of_beq_eq_true h1, Nat.eq_of_beq_eq_true h2, Nat.eq_of_beq_eq_true h3,
        eqL_eq _ _ h4, eqP_eq _ _ h5]
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (isHole_mem t _ _ _ _ _ h)

theorem stepPow_pow2 {n s p : ℕ} (hs : ∃ d, s = 2 ^ d) (hp : ∃ k, p = 2 ^ k) :
    ∃ k', stepPow n s p = 2 ^ k' := by
  obtain ⟨d, rfl⟩ := hs
  obtain ⟨k, rfl⟩ := hp
  unfold stepPow
  cases Nat.ble (Nat.mul (2 ^ k) (2 ^ d)) n
  · exact ⟨k, rfl⟩
  · exact ⟨k + d, by rw [pow_add]; rfl⟩

theorem stepPow_le {n s p : ℕ} (hp : p ≤ n) : stepPow n s p ≤ n := by
  unfold stepPow
  cases hb : Nat.ble (Nat.mul p s) n
  · exact hp
  · exact Nat.le_of_ble_eq_true hb

theorem stepPow_lt {n d p : ℕ} (hlt : n < p * 2 ^ (2 * d)) :
    n < stepPow n (2 ^ d) p * 2 ^ d := by
  unfold stepPow
  cases hb : Nat.ble (Nat.mul p (2 ^ d)) n
  · exact ble_false.mp hb
  · have e : Nat.mul p (2 ^ d) * 2 ^ d = p * 2 ^ (2 * d) := by
      change p * 2 ^ d * 2 ^ d = p * 2 ^ (2 * d); rw [mul_assoc, ← pow_add, two_mul]
    rw [cond_true, e]; exact hlt

theorem pow2Le_pow2 (n : ℕ) : ∃ k, pow2Le n = 2 ^ k := by
  unfold pow2Le
  exact stepPow_pow2 ⟨1, by norm_num⟩ (stepPow_pow2 ⟨2, by norm_num⟩ (stepPow_pow2 ⟨4, by norm_num⟩
    (stepPow_pow2 ⟨8, by norm_num⟩ (stepPow_pow2 ⟨16, by norm_num⟩ (stepPow_pow2 ⟨32, by norm_num⟩
      (stepPow_pow2 ⟨64, by norm_num⟩ ⟨0, rfl⟩))))))

theorem pow2Le_le {n : ℕ} (hn : 1 ≤ n) : pow2Le n ≤ n := by
  unfold pow2Le
  exact stepPow_le (stepPow_le (stepPow_le (stepPow_le (stepPow_le (stepPow_le (stepPow_le hn))))))

theorem pow2Le_lt {n : ℕ} (hn : n < 2 ^ 128) : n < 2 * pow2Le n := by
  unfold pow2Le
  have e64 : (18446744073709551616 : ℕ) = 2 ^ 64 := by norm_num
  have e32 : (4294967296 : ℕ) = 2 ^ 32 := by norm_num
  have e16 : (65536 : ℕ) = 2 ^ 16 := by norm_num
  have e8 : (256 : ℕ) = 2 ^ 8 := by norm_num
  have e4 : (16 : ℕ) = 2 ^ 4 := by norm_num
  have e2 : (4 : ℕ) = 2 ^ 2 := by norm_num
  have e1 : (2 : ℕ) = 2 ^ 1 := by norm_num
  rw [e64, e32, e16, e8, e4, e2, e1]
  have h1 := stepPow_lt (n := n) (d := 64) (p := 1) (by simpa using hn)
  have h2 := stepPow_lt (n := n) (d := 32) (p := _) h1
  have h3 := stepPow_lt (n := n) (d := 16) (p := _) h2
  have h4 := stepPow_lt (n := n) (d := 8) (p := _) h3
  have h5 := stepPow_lt (n := n) (d := 4) (p := _) h4
  have h6 := stepPow_lt (n := n) (d := 2) (p := _) h5
  have h7 := stepPow_lt (n := n) (d := 1) (p := _) h6
  rw [pow_one, mul_comm] at h7
  exact h7

theorem not_proper_gcd {p M : ℕ} (hp : p.Prime) :
    (and (Nat.blt 1 (Nat.gcd p M)) (Nat.blt (Nat.gcd p M) p)) = false := by
  rcases (Nat.dvd_prime hp).mp (Nat.gcd_dvd_left p M) with h | h
  · rw [h]; rfl
  · rw [h, blt_false.mpr le_rfl]; simp

theorem not_comp {p : ℕ} (hp : p.Prime) : comp p = false := by
  unfold comp
  dsimp only
  rcases (Nat.dvd_prime hp).mp (Nat.gcd_dvd_left p ALL_PRIMES) with h | h
  · rw [h]; rfl
  · rw [h, blt_false.mpr le_rfl, cond_false]
    cases Nat.blt 1 p
    · rfl
    · unfold compCol
      dsimp only
      simp only [not_proper_gcd hp, cond_false, cond_true]

theorem mem_insertOrd (v : ℕ) : ∀ (l : List ℕ) (u : ℕ), u ∈ insertOrd v l ↔ u = v ∨ u ∈ l
  | [], u => by simp [insertOrd]
  | a :: t, u => by
    have h0 : insertOrd v (a :: t) =
        cond (Nat.blt v a) (v :: a :: t) (cond (Nat.beq v a) (a :: t) (a :: insertOrd v t)) := rfl
    rw [h0]
    cases hlt : Nat.blt v a
    · cases heq : Nat.beq v a
      · rw [cond_false, cond_false, List.mem_cons, List.mem_cons, mem_insertOrd v t u]; tauto
      · have hva : v = a := Nat.eq_of_beq_eq_true heq
        subst hva; rw [cond_false, cond_true, List.mem_cons]; tauto
    · rw [cond_true, List.mem_cons]

theorem pairwise_insertOrd (v : ℕ) : ∀ (l : List ℕ), l.Pairwise (· < ·) → (insertOrd v l).Pairwise (· < ·)
  | [], _ => List.pairwise_singleton _ _
  | a :: t, h => by
    obtain ⟨ha, ht⟩ := List.pairwise_cons.mp h
    have h0 : insertOrd v (a :: t) =
        cond (Nat.blt v a) (v :: a :: t) (cond (Nat.beq v a) (a :: t) (a :: insertOrd v t)) := rfl
    rw [h0]
    cases hlt : Nat.blt v a
    · cases heq : Nat.beq v a
      · rw [cond_false, cond_false]
        have hav : a < v := by
          have h1 := blt_false.mp hlt
          have h2 := beq_false_iff.mp heq
          omega
        refine List.pairwise_cons.mpr ⟨fun u hu => ?_, pairwise_insertOrd v t ht⟩
        rcases (mem_insertOrd v t u).mp hu with rfl | hu
        · exact hav
        · exact ha u hu
      · rw [cond_false, cond_true]; exact h
    · rw [cond_true]
      have hva : v < a := Nat.blt_eq.mp hlt
      refine List.pairwise_cons.mpr ⟨fun u hu => ?_, h⟩
      rcases List.mem_cons.mp hu with rfl | hu
      · exact hva
      · exact lt_trans hva (ha u hu)

-- Section 3. Setting and invariants.

def succProd (X : List ℕ) : ℕ := (X.map (fun x => x + 1)).prod

def opens (X : List ℕ) : List ℕ :=
  X.filter (fun c => !(isClosed c) && X.all (fun x => (x + 1) % c != 0))

structure Ctx (P : Finset ℕ) (m : ℕ) : Prop where
  hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2
  hz : 3 ∉ P
  E : (2 ^ m + 1) * 2188 * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 2187 * ∏ p ∈ P, p
  s1 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P
  s3 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ∀ p' ∈ P, c ∣ p + 1 → c ∣ p' + 1 → p = p'
  s6 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ¬ c * c ∣ p + 1
  hc547 : ∀ p ∈ P, ¬ 547 ∣ p + 1
  hc257 : ∀ p ∈ P, ¬ 257 ∣ p + 1
  led : ¬ 3 ^ 8 ∣ ∏ p ∈ P, (p + 1)
  hm : 64 ≤ m

structure Base (P : Finset ℕ) (X : List ℕ) (F : List ℕ) (OQ : List (ℕ × ℕ)) (S Pi : ℕ) : Prop where
  xP : ∀ x ∈ X, x ∈ P
  nd : X.Nodup
  hS : S = succProd X
  hPi : Pi = X.prod
  oq : ∀ e ∈ OQ, e.1 ∈ X ∧ ∃ k, e.2 = 2 ^ k ∧ e.2 ≤ e.1 ∧ e.1 < 2 * e.2
  oq_desc : OQ.Pairwise (fun a b => b.1 < a.1)
  op : ∀ c ∈ opens X, ∃ e ∈ OQ, e.1 = c
  fX : ∀ x ∈ F, x ∈ X

structure Inv (P : Finset ℕ) (X : List ℕ) (N : ℕ) (F : List ℕ) (OQ : List (ℕ × ℕ)) (S Pi : ℕ) : Prop where
  base : Base P X F OQ S Pi
  hN : 1 ≤ N
  oq_lt : ∀ e ∈ OQ, e.1 < N
  cl : ∀ p ∈ P, p < N → p ∈ X
  fge : ∀ x ∈ X, N ≤ x → x ∈ F

structure Win (P : Finset ℕ) (X : List ℕ) (N PN W : ℕ) (F : List ℕ) (OQ : List (ℕ × ℕ)) (S Pi : ℕ)
    (l : List ℕ) : Prop where
  base : Base P X F OQ S Pi
  hN : 1 ≤ N
  hNW : N ≤ W
  hPN : ∃ k, PN = 2 ^ k
  hPN_l : ∀ v ∈ l, PN ≤ v ∧ v < 4 * PN
  oq_lt : ∀ e ∈ OQ, e.1 < N
  cov : ∀ p ∈ P, p < W → p ∈ X ∨ p ∈ l
  fge : ∀ x ∈ X, N ≤ x → x ∈ F
  lnotX : ∀ v ∈ l, v ∉ X
  lb : ∀ v ∈ l, N ≤ v ∧ v < W
  lsort : l.Pairwise (· < ·)

-- Section 4. Elementary lemmas on primes, opens, and the 3-adic ledger.

theorem dvd_of_primes {d D : ℕ} (hsq : ∀ c : ℕ, c.Prime → ¬ c * c ∣ d)
    (h : ∀ c : ℕ, c.Prime → c ∣ d → c ∣ D) : d ∣ D := by
  refine (Nat.dvd_iff_prime_pow_dvd_dvd D d).mpr fun c k hc hck => ?_
  rcases k with _ | _ | k
  · rw [pow_zero]; exact one_dvd _
  · rw [zero_add, pow_one] at hck ⊢; exact h c hc hck
  · exact absurd ((Dvd.intro (c ^ k) (by ring) : c * c ∣ c ^ (k + 1 + 1)).trans hck) (hsq c hc)

theorem isClosed_false {c : ℕ} : isClosed c = false ↔ c ≠ 547 ∧ c ≠ 257 := by
  unfold isClosed
  simp only [Bool.or_eq_false_iff, beq_false_iff]

theorem mem_opens_iff {X : List ℕ} {c : ℕ} :
    c ∈ opens X ↔ c ∈ X ∧ isClosed c = false ∧ ∀ x ∈ X, ¬ c ∣ x + 1 := by
  unfold opens
  rw [List.mem_filter, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, fun x hx hd => ?_⟩
    have h4 := h3 x hx
    rw [bne_iff_ne] at h4
    exact h4 (Nat.mod_eq_zero_of_dvd hd)
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, fun x hx => ?_⟩
    rw [bne_iff_ne]
    exact fun h0 => h3 x hx (Nat.dvd_of_mod_eq_zero h0)

theorem succProd_cons (y : ℕ) (X : List ℕ) : succProd (y :: X) = (y + 1) * succProd X := by
  unfold succProd; rw [List.map_cons, List.prod_cons]

theorem succProd_eq {X : List ℕ} (hn : X.Nodup) : ∏ x ∈ X.toFinset, (x + 1) = succProd X :=
  List.prod_toFinset _ hn

theorem prod_eq {X : List ℕ} (hn : X.Nodup) : ∏ x ∈ X.toFinset, x = X.prod := by
  rw [List.prod_toFinset _ hn, List.map_id']

theorem prod_mul_dvd {P : Finset ℕ} {X : List ℕ} (hXP : ∀ x ∈ X, x ∈ P) (hn : X.Nodup)
    {T : Finset ℕ} (hT : T ⊆ P) (hTX : ∀ q ∈ T, q ∉ X) :
    (∏ q ∈ T, (q + 1)) * succProd X ∣ ∏ p ∈ P, (p + 1) := by
  have hdisj : Disjoint T X.toFinset :=
    Finset.disjoint_left.mpr fun q hq hqX => hTX q hq (List.mem_toFinset.mp hqX)
  rw [← succProd_eq hn, ← Finset.prod_union hdisj]
  exact Finset.prod_dvd_prod_of_subset _ _ _
    (Finset.union_subset hT fun x hx => hXP x (List.mem_toFinset.mp hx))

theorem ledger_spec {S c : ℕ} (h : ¬ 3 ^ 8 ∣ 3 ^ c * S) : c ≤ ledgerLeftA S := by
  unfold ledgerLeftA
  by_contra hlt
  apply h
  have hstep : ∀ k t : ℕ, k ≤ c → 3 ^ t ∣ S → k + t = 8 → 3 ^ 8 ∣ 3 ^ c * S := fun k t hkc hts hkt => by
    have h1 : 3 ^ (k + t) ∣ 3 ^ k * S := by rw [pow_add]; exact Nat.mul_dvd_mul_left _ hts
    rw [hkt] at h1
    exact h1.trans (Nat.mul_dvd_mul_right (pow_dvd_pow 3 hkc) S)
  cases h0 : Nat.beq (Nat.mod S 2187) 0
  · rw [h0, cond_false] at hlt
    cases h1 : Nat.beq (Nat.mod S 729) 0
    · rw [h1, cond_false] at hlt
      cases h2 : Nat.beq (Nat.mod S 243) 0
      · rw [h2, cond_false] at hlt
        cases h3 : Nat.beq (Nat.mod S 81) 0
        · rw [h3, cond_false] at hlt
          cases h4 : Nat.beq (Nat.mod S 27) 0
          · rw [h4, cond_false] at hlt
            cases h5 : Nat.beq (Nat.mod S 9) 0
            · rw [h5, cond_false] at hlt
              cases h6 : Nat.beq (Nat.mod S 3) 0
              · rw [h6, cond_false] at hlt
                exact Dvd.dvd.mul_right (pow_dvd_pow 3 (by omega)) S
              · rw [h6, cond_true] at hlt
                exact hstep 7 1 (by omega) (Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true h6)) rfl
            · rw [h5, cond_true] at hlt
              exact hstep 6 2 (by omega) (Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true h5)) rfl
          · rw [h4, cond_true] at hlt
            exact hstep 5 3 (by omega) (Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true h4)) rfl
        · rw [h3, cond_true] at hlt
          exact hstep 4 4 (by omega) (Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true h3)) rfl
      · rw [h2, cond_true] at hlt
        exact hstep 3 5 (by omega) (Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true h2)) rfl
    · rw [h1, cond_true] at hlt
      exact hstep 2 6 (by omega) (Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true h1)) rfl
  · rw [h0, cond_true] at hlt
    exact hstep 1 7 (by omega) (Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true h0)) rfl

-- Section 5. Candidate generation soundness.

theorem pow_unique {N w a i : ℕ} (h1 : N < 2 ^ a * w) (h2 : 2 ^ a * w ≤ 2 * N)
    (h3 : N < 2 ^ i * w) (h4 : 2 ^ i * w < 2 * N) : 2 ^ a * w = 2 ^ i * w := by
  rcases Nat.lt_trichotomy a i with h | h | h
  · have h5 := Nat.mul_le_mul_right w (Nat.pow_le_pow_right (by norm_num : 0 < 2) (Nat.succ_le_of_lt h))
    have e : 2 ^ (a + 1) * w = 2 * (2 ^ a * w) := by rw [pow_succ]; ring
    rw [Nat.succ_eq_add_one, e] at h5; omega
  · rw [h]
  · have h5 := Nat.mul_le_mul_right w (Nat.pow_le_pow_right (by norm_num : 0 < 2) (Nat.succ_le_of_lt h))
    have e : 2 ^ (i + 1) * w = 2 * (2 ^ i * w) := by rw [pow_succ]; ring
    rw [Nat.succ_eq_add_one, e] at h5; omega

theorem stepP_inv {N c pc w pw k : ℕ} (hpw : ∃ a, pw = 2 ^ a) (h1 : N < pw * w) (h2 : pw * w ≤ 2 * N)
    (hk : pc = 2 ^ k) (hk1 : pc ≤ c) (hk2 : c < 2 * pc) (hcw : c * w ≤ N) :
    (∃ a', stepP N (c * w) pc pw = 2 ^ a') ∧ N < stepP N (c * w) pc pw * (c * w) ∧
      stepP N (c * w) pc pw * (c * w) ≤ 2 * N := by
  obtain ⟨a, rfl⟩ := hpw
  subst hk
  have hka : k < a := by
    by_contra hge
    have h3 : 2 ^ a ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (not_lt.mp hge)
    have h4 : 2 ^ a * w ≤ c * w := Nat.mul_le_mul_right w (h3.trans hk1)
    omega
  obtain ⟨b, rfl⟩ : ∃ b, a = k + (b + 1) := ⟨a - k - 1, by omega⟩
  have hdiv : 2 ^ (k + (b + 1)) / 2 ^ k = 2 ^ (b + 1) := by
    rw [pow_add]; exact Nat.mul_div_cancel_left _ (by positivity)
  have hlow : 2 ^ (k + (b + 1)) * w ≤ 2 ^ (b + 1) * (c * w) := by
    have e : 2 ^ (k + (b + 1)) * w = 2 ^ (b + 1) * (2 ^ k * w) := by rw [pow_add]; ring
    rw [e]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right w hk1)
  rw [stepP_eq, hdiv]
  cases hg : Nat.ble (2 ^ (b + 1) * (c * w)) (2 * N)
  · have hgt : 2 * N < 2 ^ (b + 1) * (c * w) := ble_false.mp hg
    have hhalf : 2 ^ (b + 1) / 2 = 2 ^ b := by
      rw [pow_succ]; exact Nat.mul_div_cancel _ (by norm_num)
    rw [cond_false, hhalf]
    refine ⟨⟨b, rfl⟩, ?_, ?_⟩
    · have e : 2 ^ (b + 1) * (c * w) = 2 * (2 ^ b * (c * w)) := by rw [pow_succ]; ring
      rw [e] at hgt; omega
    · have h5 : 2 ^ b * (c * w) ≤ 2 ^ b * (2 * 2 ^ k * w) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right w (Nat.le_of_lt hk2))
      have e : 2 ^ b * (2 * 2 ^ k * w) = 2 ^ (k + (b + 1)) * w := by rw [pow_add, pow_succ]; ring
      rw [e] at h5; exact h5.trans h2
  · rw [cond_true]
    exact ⟨⟨b + 1, rfl⟩, lt_of_lt_of_le h1 hlow, Nat.le_of_ble_eq_true hg⟩

theorem acc_sub_gen (N : ℕ) (F : List ℕ) : ∀ (t : List (ℕ × ℕ)) (w pw : ℕ) (acc : List ℕ) (v : ℕ),
    v ∈ acc → v ∈ gen N F t w pw acc
  | [], w, pw, acc, v, h => by
    unfold gen; dsimp only
    cases (Nat.blt N (Nat.mul pw w) && Nat.blt (Nat.mul pw w) (Nat.mul 2 N))
    · exact h
    · cases dead F (Nat.sub (Nat.mul pw w) 1)
      · exact (mem_insertOrd _ _ _).mpr (Or.inr h)
      · exact h
  | e :: t, w, pw, acc, v, h => by
    unfold gen
    cases Nat.ble (Nat.mul e.1 w) N
    · exact acc_sub_gen N F t w pw acc v h
    · exact acc_sub_gen N F t _ _ _ v (acc_sub_gen N F t w pw acc v h)

theorem gen_props (N : ℕ) (F : List ℕ) : ∀ (t : List (ℕ × ℕ)) (w pw : ℕ) (acc : List ℕ),
    acc.Pairwise (· < ·) →
    (∀ v ∈ acc, N ≤ v ∧ v < 2 * N - 1 ∧ dead F v = false) →
    (gen N F t w pw acc).Pairwise (· < ·) ∧
      (∀ v ∈ gen N F t w pw acc, N ≤ v ∧ v < 2 * N - 1 ∧ dead F v = false)
  | [], w, pw, acc, hs, hb => by
    unfold gen; dsimp only
    cases hwin : (Nat.blt N (Nat.mul pw w) && Nat.blt (Nat.mul pw w) (Nat.mul 2 N))
    · exact ⟨hs, hb⟩
    · rw [Bool.and_eq_true, Nat.blt_eq, Nat.blt_eq] at hwin
      change N < pw * w ∧ pw * w < 2 * N at hwin
      cases hd : dead F (Nat.sub (Nat.mul pw w) 1)
      · refine ⟨pairwise_insertOrd _ acc hs, fun v hv => ?_⟩
        rcases (mem_insertOrd _ acc v).mp hv with rfl | hv
        · exact ⟨by change N ≤ pw * w - 1; omega, by change pw * w - 1 < 2 * N - 1; omega, hd⟩
        · exact hb v hv
      · exact ⟨hs, hb⟩
  | e :: t, w, pw, acc, hs, hb => by
    unfold gen
    cases Nat.ble (Nat.mul e.1 w) N
    · exact gen_props N F t w pw acc hs hb
    · have h1 := gen_props N F t w pw acc hs hb
      exact gen_props N F t _ _ _ h1.1 h1.2

theorem mem_gen (N : ℕ) (F : List ℕ) : ∀ (t : List (ℕ × ℕ)),
    (∀ e ∈ t, e.1.Prime ∧ ∃ k, e.2 = 2 ^ k ∧ e.2 ≤ e.1 ∧ e.1 < 2 * e.2) →
    ∀ (w pw : ℕ) (acc : List ℕ), (∃ a, pw = 2 ^ a) → N < pw * w → pw * w ≤ 2 * N →
    ∀ d : ℕ, d ∣ (t.map Prod.fst).prod → d * w ≤ N →
    ∀ (T i : ℕ), T = 2 ^ i * (d * w) → N < T → T < 2 * N → dead F (T - 1) = false →
    T - 1 ∈ gen N F t w pw acc
  | [], _, w, pw, acc, ⟨a, ha⟩, h1, h2, d, hd, _, T, i, hT, hNT, hT2, hdead => by
    rw [List.map_nil, List.prod_nil, Nat.dvd_one] at hd
    subst hd
    rw [one_mul] at hT
    have hEq : pw * w = T := by
      rw [ha, hT]; rw [ha] at h1 h2; rw [hT] at hNT hT2
      exact pow_unique h1 h2 hNT hT2
    have hg : (Nat.blt N T && Nat.blt T (2 * N)) = true := by
      rw [Bool.and_eq_true, Nat.blt_eq, Nat.blt_eq]; exact ⟨hNT, hT2⟩
    unfold gen; dsimp only
    change T - 1 ∈ cond (Nat.blt N (pw * w) && Nat.blt (pw * w) (2 * N))
      (cond (dead F (pw * w - 1)) acc (insertOrd (pw * w - 1) acc)) acc
    rw [hEq, hg, cond_true, hdead, cond_false]
    exact (mem_insertOrd _ _ _).mpr (Or.inl rfl)
  | e :: t, hl, w, pw, acc, hpw, h1, h2, d, hd, hle, T, i, hT, hNT, hT2, hdead => by
    have he := hl e List.mem_cons_self
    have ht : ∀ x ∈ t, x.1.Prime ∧ ∃ k, x.2 = 2 ^ k ∧ x.2 ≤ x.1 ∧ x.1 < 2 * x.2 :=
      fun x hx => hl x (List.mem_cons_of_mem _ hx)
    rw [List.map_cons, List.prod_cons] at hd
    unfold gen
    by_cases hcd : e.1 ∣ d
    · obtain ⟨d', rfl⟩ := hcd
      have hd' : d' ∣ (t.map Prod.fst).prod := Nat.dvd_of_mul_dvd_mul_left he.1.pos hd
      have hd'0 : 0 < d' := by
        rcases Nat.eq_zero_or_pos d' with h0 | h0
        · rw [h0, mul_zero, zero_mul, mul_zero] at hT; omega
        · exact h0
      have hcw : e.1 * w ≤ N := (Nat.mul_le_mul_right w (Nat.le_mul_of_pos_right e.1 hd'0)).trans hle
      have hg : Nat.ble (Nat.mul e.1 w) N = true := Nat.ble_eq_true_of_le hcw
      obtain ⟨k, hk, hk1, hk2⟩ := he.2
      obtain ⟨hpw', h1', h2'⟩ := stepP_inv hpw h1 h2 hk hk1 hk2 hcw
      rw [hg, cond_true]
      refine mem_gen N F t ht (e.1 * w) (stepP N (e.1 * w) e.2 pw) _ hpw' h1' h2' d' hd' ?_ T i ?_ hNT hT2 hdead
      · have e2 : d' * (e.1 * w) = e.1 * d' * w := by ring
        rw [e2]; exact hle
      · rw [hT]; ring
    · have hcop : Nat.Coprime d e.1 := ((Nat.Prime.coprime_iff_not_dvd he.1).mpr hcd).symm
      rw [mul_comm] at hd
      have hd' : d ∣ (t.map Prod.fst).prod := Nat.Coprime.dvd_of_dvd_mul_right hcop hd
      have ih := mem_gen N F t ht w pw acc hpw h1 h2 d hd' hle T i hT hNT hT2 hdead
      cases hg : Nat.ble (Nat.mul e.1 w) N
      · rw [cond_false]; exact ih
      · rw [cond_true]; exact acc_sub_gen N F t _ _ _ _ ih

theorem acc_sub_genZ (N : ℕ) (F : List ℕ) (OQ : List (ℕ × ℕ)) (S : ℕ) :
    ∀ (k w pw : ℕ) (acc : List ℕ) (v : ℕ), v ∈ acc → v ∈ genZ N F OQ S k w pw acc
  | 0, _, _, _, _, h => h
  | k + 1, w, pw, acc, v, h => by
    unfold genZ
    cases (Nat.ble w N && !(Nat.beq (Nat.mod (Nat.mul w S) 6561) 0))
    · exact h
    · exact acc_sub_genZ N F OQ S k _ _ _ v (acc_sub_gen N F OQ w pw acc v h)

theorem genZ_props (N : ℕ) (F : List ℕ) (OQ : List (ℕ × ℕ)) (S : ℕ) :
    ∀ (k w pw : ℕ) (acc : List ℕ),
    acc.Pairwise (· < ·) →
    (∀ v ∈ acc, N ≤ v ∧ v < 2 * N - 1 ∧ dead F v = false) →
    (genZ N F OQ S k w pw acc).Pairwise (· < ·) ∧
      (∀ v ∈ genZ N F OQ S k w pw acc, N ≤ v ∧ v < 2 * N - 1 ∧ dead F v = false)
  | 0, _, _, _, hs, hb => ⟨hs, hb⟩
  | k + 1, w, pw, acc, hs, hb => by
    unfold genZ
    cases (Nat.ble w N && !(Nat.beq (Nat.mod (Nat.mul w S) 6561) 0))
    · exact ⟨hs, hb⟩
    · have h1 := gen_props N F OQ w pw acc hs hb
      exact genZ_props N F OQ S k _ _ _ h1.1 h1.2

theorem mem_genZ (N : ℕ) (F : List ℕ) (OQ : List (ℕ × ℕ)) (S : ℕ)
    (hOQ : ∀ e ∈ OQ, e.1.Prime ∧ ∃ k, e.2 = 2 ^ k ∧ e.2 ≤ e.1 ∧ e.1 < 2 * e.2) :
    ∀ (k w pw : ℕ) (acc : List ℕ), (∃ a, pw = 2 ^ a) → N < pw * w → pw * w ≤ 2 * N →
    ∀ (j d : ℕ), j < k → d ∣ (OQ.map Prod.fst).prod → 3 ^ j * w * d ≤ N →
    ¬ 3 ^ 8 ∣ 3 ^ j * w * S →
    ∀ (T i : ℕ), T = 2 ^ i * (3 ^ j * w * d) → N < T → T < 2 * N → dead F (T - 1) = false →
    T - 1 ∈ genZ N F OQ S k w pw acc
  | 0, _, _, _, _, _, _, _, _, hj, _, _, _, _, _, _, _, _, _ => absurd hj (Nat.not_lt_zero _)
  | k + 1, w, pw, acc, hpw, h1, h2, j, d, hj, hd, hle, hled, T, i, hT, hNT, hT2, hdead => by
    have hd0 : 0 < d := by
      rcases Nat.eq_zero_or_pos d with h0 | h0
      · rw [h0, mul_zero, mul_zero] at hT; omega
      · exact h0
    have hw0 : 0 < w := by
      rcases Nat.eq_zero_or_pos w with h0 | h0
      · rw [h0, mul_zero, zero_mul, mul_zero] at hT; omega
      · exact h0
    have hzj : 0 < 3 ^ j := by positivity
    have hwN : w ≤ N := ((Nat.le_mul_of_pos_left w hzj).trans (Nat.le_mul_of_pos_right _ hd0)).trans hle
    have hguard : (Nat.ble w N && !(Nat.beq (Nat.mod (Nat.mul w S) 6561) 0)) = true := by
      rw [Bool.and_eq_true, Bool.not_eq_true', beq_false_iff]
      refine ⟨Nat.ble_eq_true_of_le hwN, fun h0 => hled ?_⟩
      have e : 3 ^ j * w * S = 3 ^ j * (w * S) := by ring
      rw [e]
      have h6561 : (6561 : ℕ) = 3 ^ 8 := by norm_num
      rw [h6561] at h0
      exact Dvd.dvd.mul_left (Nat.dvd_of_mod_eq_zero h0) _
    unfold genZ
    change T - 1 ∈ cond (Nat.ble w N && !(Nat.beq (Nat.mod (Nat.mul w S) 6561) 0))
      (genZ N F OQ S k (Nat.mul 3 w) (stepP N (Nat.mul 3 w) 2 pw) (gen N F OQ w pw acc)) acc
    rw [hguard, cond_true]
    rcases j with _ | j
    · apply acc_sub_genZ
      rw [pow_zero, one_mul] at hT hle
      refine mem_gen N F OQ hOQ w pw acc hpw h1 h2 d hd ?_ T i ?_ hNT hT2 hdead
      · rw [mul_comm]; exact hle
      · rw [hT, mul_comm d w]
    · have hZw : 3 * w ≤ N :=
        ((Nat.mul_le_mul_right w (Nat.le_self_pow (by omega) 3)).trans (Nat.le_mul_of_pos_right _ hd0)).trans hle
      obtain ⟨hpw', h1', h2'⟩ := stepP_inv (c := 3) (pc := 2) (k := 1) hpw h1 h2 (by norm_num)
        (by norm_num) (by norm_num) hZw
      have e : 3 ^ j * (3 * w) = 3 ^ (j + 1) * w := by rw [pow_succ]; ring
      refine mem_genZ N F OQ S hOQ k (3 * w) (stepP N (3 * w) 2 pw) _ hpw' h1' h2' j d (by omega) hd ?_ ?_
        T i ?_ hNT hT2 hdead
      · rw [e]; exact hle
      · rw [e]; exact hled
      · rw [e]; exact hT

theorem cand_mem {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X : List ℕ} {N : ℕ} {F : List ℕ}
    {OQ : List (ℕ × ℕ)} {S Pi : ℕ} (i : Inv P X N F OQ S Pi) (hNlt : N < 2 ^ 64)
    {p : ℕ} (hp : p ∈ P) (hpN : ¬ p < N) (hpW : p < 2 * N - 1) (hpX : p ∉ X) :
    p ∈ genZ N F OQ S 8 1 (2 * pow2Le N) [] := by
  have b := i.base
  have hpp := (C.hP p hp).1
  have hp2 := (C.hP p hp).2
  have hpodd : p % 2 = 1 := by
    rcases hpp.eq_two_or_odd with h2 | h2
    · exact absurd h2 hp2
    · exact h2
  obtain ⟨k2, u, hu, hiu⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := p + 1) (by omega) 2 (by norm_num)
  have hu0 : u ≠ 0 := by rintro rfl; rw [mul_zero] at hiu; omega
  obtain ⟨j, d, hd, hjd⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := u) hu0 3 (by norm_num)
  have hdvd : d ∣ p + 1 := ⟨2 ^ k2 * 3 ^ j, by rw [hiu, hjd]; ring⟩
  have hprime : ∀ c : ℕ, c.Prime → c ∣ d → c ≠ 2 ∧ c ≠ 3 := fun c _ hcd =>
    ⟨fun h2 => hu (by rw [hjd]; exact (h2 ▸ hcd).mul_left _), fun hz => hd (hz ▸ hcd)⟩
  have hopen : ∀ c : ℕ, c.Prime → c ∣ d → c ∈ opens X := fun c hc hcd => by
    obtain ⟨hc2, hcz⟩ := hprime c hc hcd
    have hcp : c ∣ p + 1 := hcd.trans hdvd
    have hcP : c ∈ P := C.s1 c hc hc2 hcz p hp hcp
    have h2c := two_mul_le hc hc2 hpp hp2 hcp
    have hcX : c ∈ X := i.cl c hcP (by omega)
    refine mem_opens_iff.mpr ⟨hcX, isClosed_false.mpr ⟨fun e => C.hc547 p hp (e ▸ hcp), fun e => C.hc257 p hp (e ▸ hcp)⟩, fun x hx hcx => ?_⟩
    exact hpX ((C.s3 c hc hc2 hcz p hp x (b.xP x hx) hcp hcx) ▸ hx)
  have hdD : d ∣ (OQ.map Prod.fst).prod := dvd_of_primes
    (fun c hc hcc => by
      obtain ⟨hc2, hcz⟩ := hprime c hc ((Dvd.intro c rfl : c ∣ c * c).trans hcc)
      exact C.s6 c hc hc2 hcz p hp (hcc.trans hdvd))
    (fun c hc hcd => by
      obtain ⟨e, he, hec⟩ := b.op c (hopen c hc hcd)
      exact hec ▸ List.dvd_prod (List.mem_map.mpr ⟨e, he, rfl⟩))
  have hjdvd : 3 ^ j ∣ p + 1 := ⟨2 ^ k2 * d, by rw [hiu, hjd]; ring⟩
  have hjL : j < 8 := by
    by_contra hj
    exact C.led (((pow_dvd_pow 3 (by omega : 8 ≤ j)).trans hjdvd).trans
      (Finset.dvd_prod_of_mem (fun q => q + 1) hp))
  have hi1 : 1 ≤ k2 := by
    by_contra hi
    have hi0 : k2 = 0 := by omega
    rw [hi0, pow_zero, one_mul] at hiu
    exact hu ⟨(p + 1) / 2, by omega⟩
  have hpw : p + 1 = 2 ^ k2 * (3 ^ j * 1 * d) := by rw [hiu, hjd]; ring
  have hwN : 3 ^ j * 1 * d ≤ N := by
    by_contra hNw
    have h2 : 2 ^ 1 * (3 ^ j * 1 * d) ≤ 2 ^ k2 * (3 ^ j * 1 * d) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hi1)
    omega
  have hled : ¬ 3 ^ 8 ∣ 3 ^ j * 1 * S := fun h2 => by
    rw [mul_one, b.hS] at h2
    have h3 : 3 ^ j * succProd X ∣ (p + 1) * succProd X := Nat.mul_dvd_mul_right hjdvd _
    have h4 := prod_mul_dvd b.xP b.nd (T := {p}) (Finset.singleton_subset_iff.mpr hp)
      (fun q hq => (Finset.mem_singleton.mp hq) ▸ hpX)
    rw [Finset.prod_singleton] at h4
    exact C.led (h2.trans (h3.trans h4))
  have hdead : dead F p = false := by
    unfold dead
    simp only [Bool.or_eq_false_iff, beq_false_iff]
    refine ⟨fun e => C.hz (e ▸ hp), ?_, not_comp hpp⟩
    by_contra hm
    rw [Bool.not_eq_false, memB_iff] at hm
    exact hpX (b.fX p hm)
  obtain ⟨kp, hkp⟩ := pow2Le_pow2 N
  have hple := pow2Le_le i.hN
  have hplt := pow2Le_lt (lt_trans hNlt (by norm_num : 2 ^ 64 < 2 ^ 128))
  have hmem := mem_genZ N F OQ S
    (fun e he => ⟨(C.hP _ (b.xP _ (b.oq e he).1)).1, (b.oq e he).2⟩) 8 1 (2 * pow2Le N) []
    ⟨kp + 1, by rw [hkp, pow_succ]; ring⟩ (by omega) (by omega)
    j d hjL hdD hwN hled (p + 1) k2 hpw (by omega) (by omega) (by rwa [Nat.add_sub_cancel])
  rwa [Nat.add_sub_cancel] at hmem

-- Section 6. Upper bound, jump floor, Mersenne tail, minChildRoot bounds, and `low_kill`.

theorem up_kill_list {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X : List ℕ}
    (hXP : ∀ x ∈ X, x ∈ P) (hXn : X.Nodup) (hchk : upOkA X.prod (succProd X) = true) : False := by
  unfold upOkA at hchk
  rw [Nat.ble_eq] at hchk
  have hF : X.toFinset ⊆ P := fun x hx => hXP x (List.mem_toFinset.mp hx)
  have h1 := Finset.prod_sdiff hF (f := fun p => p + 1)
  have h2 := Finset.prod_sdiff hF (f := fun p => p)
  rw [succProd_eq hXn] at h1
  rw [prod_eq hXn] at h2
  have hQ : ∏ p ∈ P \ X.toFinset, p ≤ ∏ p ∈ P \ X.toFinset, (p + 1) :=
    Finset.prod_le_prod (fun i _ => Nat.zero_le _) (fun i _ => Nat.le_succ i)
  have hpos : 0 < ∏ p ∈ P \ X.toFinset, (p + 1) := Finset.prod_pos fun p _ => Nat.succ_pos p
  have hSpos : 0 < succProd X := by
    unfold succProd
    exact List.prod_pos (fun a ha => by obtain ⟨x, -, rfl⟩ := List.mem_map.mp ha; exact Nat.succ_pos x)
  have E := C.E
  rw [← h1, ← h2] at E
  have key : 2 ^ (m + 1) * 2187 * ((∏ p ∈ P \ X.toFinset, p) * X.prod) <
      (2 ^ m + 1) * 2188 * ((∏ p ∈ P \ X.toFinset, (p + 1)) * succProd X) :=
    calc 2 ^ (m + 1) * 2187 * ((∏ p ∈ P \ X.toFinset, p) * X.prod)
        = 2 ^ m * ((∏ p ∈ P \ X.toFinset, p) * (4374 * X.prod)) := by ring
      _ ≤ 2 ^ m * ((∏ p ∈ P \ X.toFinset, (p + 1)) * (2188 * succProd X)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul hQ hchk)
      _ < (2 ^ m + 1) * ((∏ p ∈ P \ X.toFinset, (p + 1)) * (2188 * succProd X)) :=
          Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (Nat.mul_pos hpos (Nat.mul_pos (by norm_num) hSpos))
      _ = (2 ^ m + 1) * 2188 * ((∏ p ∈ P \ X.toFinset, (p + 1)) * succProd X) := by ring
  exact absurd E.symm (Nat.ne_of_lt key)

theorem up_kill {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X F : List ℕ}
    {OQ : List (ℕ × ℕ)} {S Pi : ℕ} (b : Base P X F OQ S Pi) (hchk : upOkA Pi S = true) : False :=
  up_kill_list C b.xP b.nd (b.hS ▸ b.hPi ▸ hchk)

theorem jump_inv {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X : List ℕ} {N : ℕ} {F : List ℕ}
    {OQ : List (ℕ × ℕ)} {S Pi : ℕ} (i : Inv P X N F OQ S Pi) (hup : upOkA Pi S = false) :
    Inv P X (maxN N (jumpFloor S Pi)) (keepGe (maxN N (jumpFloor S Pi)) F) OQ S Pi := by
  have b := i.base
  rw [maxN_eq]
  have hlt : 2188 * S < 4374 * Pi := by
    unfold upOkA at hup
    exact ble_false.mp hup
  have hge : N ≤ max N (jumpFloor S Pi) := le_max_left _ _
  refine ⟨⟨b.xP, b.nd, b.hS, b.hPi, b.oq, b.oq_desc, b.op, fun x hx => b.fX x ((mem_keepGe _ F x).mp hx).1⟩,
    le_trans i.hN hge, fun e he => lt_of_lt_of_le (i.oq_lt e he) hge,
    fun p hp hpM => ?_, fun x hx hxM => (mem_keepGe _ F x).mpr ⟨i.fge x hx (le_trans hge hxM), hxM⟩⟩
  by_cases hpN : p < N
  · exact i.cl p hp hpN
  · by_contra hpX
    have hpJ : p < jumpFloor S Pi := by omega
    unfold jumpFloor at hpJ
    have hple : p ≤ 2188 * S / (4374 * Pi - 2188 * S) := by
      change p < 2188 * S / (4374 * Pi - 2188 * S) + 1 at hpJ; omega
    have hm := (Nat.le_div_iff_mul_le (by omega : 0 < 4374 * Pi - 2188 * S)).mp hple
    have hup' : upOkA (p :: X).prod (succProd (p :: X)) = true := by
      rw [List.prod_cons, succProd_cons, ← b.hPi, ← b.hS]
      unfold upOkA
      apply Nat.ble_eq_true_of_le
      change 4374 * (p * Pi) ≤ 2188 * ((p + 1) * S)
      have h1 : 4374 * (p * Pi) = p * (4374 * Pi - 2188 * S) + p * (2188 * S) := by
        rw [← Nat.mul_add, Nat.sub_add_cancel hlt.le]; ring
      have h2 : 2188 * ((p + 1) * S) = 2188 * S + p * (2188 * S) := by ring
      omega
    exact up_kill_list C (fun x hx => (List.mem_cons.mp hx).elim (fun e => e ▸ hp) (b.xP x))
      (List.nodup_cons.mpr ⟨hpX, b.nd⟩) hup'

-- Mersenne prime classification below 2^61 - 1

def mFacs : List ℕ := [1, 1, 1, 1, 3, 1, 3, 1, 3, 7, 3, 23, 3, 1, 3, 7, 3, 1, 3, 1, 3, 7, 3, 47, 3, 31, 3, 7, 3, 233, 3, 1, 3, 7, 3, 31, 3, 223, 3, 7, 3, 13367, 3, 431, 3, 7, 3, 2351, 3, 127, 3, 7, 3, 6361, 3, 23, 3, 7, 3, 179951, 3]

theorem mFacs_ok : ∀ i : Fin 61,
    i.1 ∈ ([0, 1, 2, 3, 5, 7, 13, 17, 19, 31] : List ℕ) ∨
      (let d := mFacs.getD i.1 1
       1 < d ∧ d < 2 ^ i.1 - 1 ∧ (2 ^ i.1 - 1) % d = 0) := by
  decide +kernel

theorem mersenne_lt_61 {q k : ℕ} (hq : q.Prime) (h5 : 5 ≤ q) (hk : q + 1 = 2 ^ k)
    (hlt : q < 2 ^ 61 - 1) :
    q ∈ ({7, 31, 127, 8191, 131071, 524287, 2147483647} : Finset ℕ) := by
  have hk61 : k < 61 := by
    by_contra hge
    have : 2 ^ 61 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (not_lt.mp hge)
    omega
  rcases mFacs_ok ⟨k, hk61⟩ with hmem | ⟨hd1, hdlt, hdmod⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with hk0 | hk0 | hk0 | hk0 | hk0 | hk0 | hk0 | hk0 | hk0 | hk0
    · subst hk0; norm_num at hk; omega
    · subst hk0; norm_num at hk; omega
    · subst hk0; norm_num at hk; omega
    · subst hk0; norm_num at hk; have hqeq : q = 7 := by omega
      subst hqeq; decide
    · subst hk0; norm_num at hk; have hqeq : q = 31 := by omega
      subst hqeq; decide
    · subst hk0; norm_num at hk; have hqeq : q = 127 := by omega
      subst hqeq; decide
    · subst hk0; norm_num at hk; have hqeq : q = 8191 := by omega
      subst hqeq; decide
    · subst hk0; norm_num at hk; have hqeq : q = 131071 := by omega
      subst hqeq; decide
    · subst hk0; norm_num at hk; have hqeq : q = 524287 := by omega
      subst hqeq; decide
    · subst hk0; norm_num at hk; have hqeq : q = 2147483647 := by omega
      subst hqeq; decide
  · have hqeq : q = 2 ^ k - 1 := by omega
    rw [← hqeq] at hdlt hdmod
    rcases (Nat.dvd_prime hq).mp (Nat.dvd_of_mod_eq_zero hdmod) with h1 | h1 <;> omega

theorem prod_le_of_subset_one {s t : Finset ℕ} {f : ℕ → ℚ} (hst : s ⊆ t)
    (hf : ∀ x ∈ t, 1 ≤ f x) : ∏ x ∈ s, f x ≤ ∏ x ∈ t, f x := by
  rw [← Finset.prod_sdiff hst]
  have h1 : (1 : ℚ) ≤ ∏ x ∈ t \ s, f x := by
    refine Finset.prod_induction f (fun x => (1 : ℚ) ≤ x) (fun a b ha hb => one_le_mul_of_one_le_of_one_le ha hb)
      le_rfl (fun x hx => hf x (Finset.mem_sdiff.mp hx).1)
  have h0 : (0 : ℚ) ≤ ∏ x ∈ s, f x :=
    Finset.prod_nonneg fun x hx => le_trans zero_le_one (hf x (hst hx))
  simpa using mul_le_mul_of_nonneg_right h1 h0

theorem mersenneTail_spec {N : ℕ} (hN5 : 5 ≤ N) {T : Finset ℕ}
    (hT : ∀ q ∈ T, q.Prime ∧ N ≤ q ∧ ∃ k, q + 1 = 2 ^ k) :
    0 < (mersenneTail N).2 ∧
      ∏ q ∈ T, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ ((mersenneTail N).1 : ℚ) / ((mersenneTail N).2 : ℚ) := by
  classical
  set M61 : ℕ := 2305843009213693951
  have hM61eq : M61 = 2 ^ 61 - 1 := by norm_num
  have hsplit := Finset.prod_filter_mul_prod_filter_not T (fun q => q < M61)
    (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1))
  have hB1 : ∀ q : ℕ, 2 ≤ q → (1 : ℚ) ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) := fun q hq => by
    have hq2 : (2 : ℚ) ≤ q := by exact_mod_cast hq
    rw [le_div_iff₀ (by linarith)]; linarith
  have hB0 : ∀ q ∈ T, (0 : ℚ) ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) := fun q hq =>
    le_trans zero_le_one (hB1 q (hT q hq).1.two_le)
  have hbig : ∏ q ∈ T.filter (fun q => ¬ q < M61), (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((max N M61 : ℕ) : ℚ) + 1) / (((max N M61 : ℕ) : ℚ) - 3) := by
    refine tail_bound _ (T.filter (fun q => ¬ q < M61)) (max N M61) rfl (by omega)
      (fun q hq => by
        obtain ⟨hqT, hge⟩ := Finset.mem_filter.mp hq
        have := (hT q hqT).2.1
        omega)
      (fun q hq q' hq' hlt => ?_)
    obtain ⟨k, hk⟩ := (hT q (Finset.mem_filter.mp hq).1).2.2
    obtain ⟨k', hk'⟩ := (hT q' (Finset.mem_filter.mp hq').1).2.2
    have hkk : k < k' := by
      by_contra hge
      have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (not_lt.mp hge)
      omega
    have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (Nat.succ_le_of_lt hkk)
    rw [pow_succ] at this; omega
  have hsmall_mem : ∀ q ∈ T.filter (fun q => q < M61),
      N ≤ q ∧ q ∈ ({7, 31, 127, 8191, 131071, 524287, 2147483647} : Finset ℕ) := by
    intro q hq
    obtain ⟨hqT, hqlt⟩ := Finset.mem_filter.mp hq
    obtain ⟨hqp, hqN, k, hk⟩ := hT q hqT
    exact ⟨hqN, mersenne_lt_61 hqp (by omega) hk (hM61eq ▸ hqlt)⟩
  have hbig0 : (0 : ℚ) ≤ ∏ q ∈ T.filter (fun q => ¬ q < M61), (((q : ℚ) + 1) / ((q : ℚ) - 1)) :=
    Finset.prod_nonneg fun q hq => hB0 q (Finset.mem_filter.mp hq).1
  unfold mersenneTail
  by_cases h1 : N ≤ 7
  · rw [Nat.ble_eq_true_of_le h1, cond_true]
    refine ⟨by norm_num, ?_⟩
    have hsub : T.filter (fun q => q < M61) ⊆ ({7, 31, 127, 8191, 131071, 524287, 2147483647} : Finset ℕ) :=
      fun q hq => (hsmall_mem q hq).2
    have hs := prod_le_of_subset_one hsub (fun x hx => hB1 x (by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega))
    have hmax : max N M61 = M61 := max_eq_right (by omega)
    rw [hmax] at hbig; rw [← hsplit]
    exact (mul_le_mul hs hbig hbig0 (Finset.prod_nonneg fun x hx => le_trans zero_le_one (hB1 x (by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega)))).trans (by norm_num [Finset.prod_insert, Finset.prod_singleton, M61])
  · rw [ble_false.mpr (not_le.mp h1), cond_false]
    by_cases h2 : N ≤ 31
    · rw [Nat.ble_eq_true_of_le h2, cond_true]
      refine ⟨by norm_num, ?_⟩
      have hsub : T.filter (fun q => q < M61) ⊆ ({31, 127, 8191, 131071, 524287, 2147483647} : Finset ℕ) := by
        intro q hq; obtain ⟨hqN, hqm⟩ := hsmall_mem q hq
        simp only [Finset.mem_insert, Finset.mem_singleton] at hqm ⊢
        rcases hqm with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
      have hs := prod_le_of_subset_one hsub (fun x hx => hB1 x (by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> omega))
      have hmax : max N M61 = M61 := max_eq_right (by omega)
      rw [hmax] at hbig; rw [← hsplit]
      exact (mul_le_mul hs hbig hbig0 (Finset.prod_nonneg fun x hx => le_trans zero_le_one (hB1 x (by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> omega)))).trans (by norm_num [Finset.prod_insert, Finset.prod_singleton, M61])
    · rw [ble_false.mpr (not_le.mp h2), cond_false]
      by_cases h3 : N ≤ 127
      · rw [Nat.ble_eq_true_of_le h3, cond_true]
        refine ⟨by norm_num, ?_⟩
        have hsub : T.filter (fun q => q < M61) ⊆ ({127, 8191, 131071, 524287, 2147483647} : Finset ℕ) := by
          intro q hq; obtain ⟨hqN, hqm⟩ := hsmall_mem q hq
          simp only [Finset.mem_insert, Finset.mem_singleton] at hqm ⊢
          rcases hqm with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
        have hs := prod_le_of_subset_one hsub (fun x hx => hB1 x (by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl <;> omega))
        have hmax : max N M61 = M61 := max_eq_right (by omega)
        rw [hmax] at hbig; rw [← hsplit]
        exact (mul_le_mul hs hbig hbig0 (Finset.prod_nonneg fun x hx => le_trans zero_le_one (hB1 x (by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl <;> omega)))).trans (by norm_num [Finset.prod_insert, Finset.prod_singleton, M61])
      · rw [ble_false.mpr (not_le.mp h3), cond_false]
        by_cases h4 : N ≤ 8191
        · rw [Nat.ble_eq_true_of_le h4, cond_true]
          refine ⟨by norm_num, ?_⟩
          have hsub : T.filter (fun q => q < M61) ⊆ ({8191, 131071, 524287, 2147483647} : Finset ℕ) := by
            intro q hq; obtain ⟨hqN, hqm⟩ := hsmall_mem q hq
            simp only [Finset.mem_insert, Finset.mem_singleton] at hqm ⊢
            rcases hqm with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
          have hs := prod_le_of_subset_one hsub (fun x hx => hB1 x (by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl | rfl <;> omega))
          have hmax : max N M61 = M61 := max_eq_right (by omega)
          rw [hmax] at hbig; rw [← hsplit]
          exact (mul_le_mul hs hbig hbig0 (Finset.prod_nonneg fun x hx => le_trans zero_le_one (hB1 x (by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl | rfl <;> omega)))).trans (by norm_num [Finset.prod_insert, Finset.prod_singleton, M61])
        · rw [ble_false.mpr (not_le.mp h4), cond_false]
          by_cases h5 : N ≤ 131071
          · rw [Nat.ble_eq_true_of_le h5, cond_true]
            refine ⟨by norm_num, ?_⟩
            have hsub : T.filter (fun q => q < M61) ⊆ ({131071, 524287, 2147483647} : Finset ℕ) := by
              intro q hq; obtain ⟨hqN, hqm⟩ := hsmall_mem q hq
              simp only [Finset.mem_insert, Finset.mem_singleton] at hqm ⊢
              rcases hqm with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
            have hs := prod_le_of_subset_one hsub (fun x hx => hB1 x (by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl | rfl <;> omega))
            have hmax : max N M61 = M61 := max_eq_right (by omega)
            rw [hmax] at hbig; rw [← hsplit]
            exact (mul_le_mul hs hbig hbig0 (Finset.prod_nonneg fun x hx => le_trans zero_le_one (hB1 x (by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl | rfl <;> omega)))).trans (by norm_num [Finset.prod_insert, Finset.prod_singleton, M61])
          · rw [ble_false.mpr (not_le.mp h5), cond_false]
            by_cases h6 : N ≤ 524287
            · rw [Nat.ble_eq_true_of_le h6, cond_true]
              refine ⟨by norm_num, ?_⟩
              have hsub : T.filter (fun q => q < M61) ⊆ ({524287, 2147483647} : Finset ℕ) := by
                intro q hq; obtain ⟨hqN, hqm⟩ := hsmall_mem q hq
                simp only [Finset.mem_insert, Finset.mem_singleton] at hqm ⊢
                rcases hqm with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
              have hs := prod_le_of_subset_one hsub (fun x hx => hB1 x (by
                simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                rcases hx with rfl | rfl <;> omega))
              have hmax : max N M61 = M61 := max_eq_right (by omega)
              rw [hmax] at hbig; rw [← hsplit]
              exact (mul_le_mul hs hbig hbig0 (Finset.prod_nonneg fun x hx => le_trans zero_le_one (hB1 x (by
                simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                rcases hx with rfl | rfl <;> omega)))).trans (by norm_num [Finset.prod_insert, Finset.prod_singleton, M61])
            · rw [ble_false.mpr (not_le.mp h6), cond_false]
              by_cases h7 : N ≤ 2147483647
              · rw [Nat.ble_eq_true_of_le h7, cond_true]
                refine ⟨by norm_num, ?_⟩
                have hsub : T.filter (fun q => q < M61) ⊆ ({2147483647} : Finset ℕ) := by
                  intro q hq; obtain ⟨hqN, hqm⟩ := hsmall_mem q hq
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hqm ⊢
                  rcases hqm with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
                have hs := prod_le_of_subset_one hsub (fun x hx => hB1 x (by
                  simp only [Finset.mem_singleton] at hx; subst hx; omega))
                have hmax : max N M61 = M61 := max_eq_right (by omega)
                rw [hmax] at hbig; rw [← hsplit]
                exact (mul_le_mul hs hbig hbig0 (Finset.prod_nonneg fun x hx => le_trans zero_le_one (hB1 x (by
                  simp only [Finset.mem_singleton] at hx; subst hx; omega)))).trans (by norm_num [Finset.prod_insert, Finset.prod_singleton, M61])
              · rw [ble_false.mpr (not_le.mp h7), cond_false]
                by_cases h8 : N ≤ 2305843009213693951
                · rw [Nat.ble_eq_true_of_le h8, cond_true]
                  refine ⟨by norm_num, ?_⟩
                  have hempty : T.filter (fun q => q < M61) = ∅ := by
                    ext q; simp only [Finset.notMem_empty, iff_false]
                    intro hq; obtain ⟨hqN, hqm⟩ := hsmall_mem q hq
                    simp only [Finset.mem_insert, Finset.mem_singleton] at hqm
                    rcases hqm with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
                  have hmax : max N M61 = M61 := max_eq_right (by omega)
                  rw [hmax] at hbig
                  rw [← hsplit, hempty, Finset.prod_empty, one_mul]
                  exact hbig.trans (by norm_num [M61])
                · rw [ble_false.mpr (not_le.mp h8), cond_false]
                  refine ⟨by change 0 < N - 3; omega, ?_⟩
                  have hempty : T.filter (fun q => q < M61) = ∅ := by
                    ext q; simp only [Finset.notMem_empty, iff_false]
                    intro hq; have h1 := (Finset.mem_filter.mp hq).2
                    have h2 := (hT q (Finset.mem_filter.mp hq).1).2.1
                    omega
                  have hmax : max N M61 = N := max_eq_left (by omega)
                  rw [hmax] at hbig
                  rw [← hsplit, hempty, Finset.prod_empty, one_mul]
                  have he1 : ((Nat.succ N : ℕ) : ℚ) = (N : ℚ) + 1 := by push_cast; ring
                  have he2 : ((Nat.sub N 3 : ℕ) : ℚ) = (N : ℚ) - 3 := by
                    change (((N - 3 : ℕ) : ℚ)) = (N : ℚ) - 3
                    rw [Nat.cast_sub (by omega)]; norm_num
                  rw [he1, he2]; exact hbig

-- Subset-product least-child lower bounds for R_A and R_B

def PwOk (N d pw : ℕ) : Prop :=
  (∃ a, pw = 2 ^ a) ∧ (d ≤ N → N < pw * d ∧ pw * d ≤ 2 * N) ∧ (N < d → pw = 2)

theorem pwOk_step {N d pw c pc k : ℕ} (hpw : PwOk N d pw) (hc1 : 1 ≤ c)
    (hk : pc = 2 ^ k) (hk1 : pc ≤ c) (hk2 : c < 2 * pc) :
    PwOk N (c * d) (cond (Nat.ble (Nat.mul c d) N) (stepP N (Nat.mul c d) pc pw) 2) := by
  cases hb : Nat.ble (Nat.mul c d) N
  · rw [cond_false]
    have hgt : N < c * d := ble_false.mp hb
    exact ⟨⟨1, by norm_num⟩, fun hle => absurd hle (not_le.mpr hgt), fun _ => rfl⟩
  · rw [cond_true]
    have hle : c * d ≤ N := Nat.le_of_ble_eq_true hb
    have hdN : d ≤ N := le_trans (Nat.le_mul_of_pos_left d hc1) hle
    obtain ⟨h1, h2⟩ := hpw.2.1 hdN
    obtain ⟨hpw', h1', h2'⟩ := stepP_inv hpw.1 h1 h2 hk hk1 hk2 hle
    exact ⟨hpw', fun _ => ⟨h1', h2'⟩, fun hgt => absurd hle (not_le.mpr hgt)⟩

theorem pwOk_one {N PN k : ℕ} (hPN : PN = 2 ^ k) (h1 : PN ≤ N) (h2 : N < 2 * PN) :
    PwOk N 1 (Nat.mul 2 PN) := by
  refine ⟨⟨k + 1, by change 2 * PN = 2 ^ (k + 1); rw [hPN, pow_succ]; ring⟩,
    fun _ => ⟨by change N < 2 * PN * 1; omega, by change 2 * PN * 1 ≤ 2 * N; omega⟩,
    fun hgt => by omega⟩

theorem pwOk_to_pow {N d pw q i : ℕ} (hpw : PwOk N d pw) (hi : 1 ≤ i) (hNq : N ≤ q)
    (hq1 : q + 1 = 2 ^ i * d) : ∃ a, pw = 2 ^ a ∧ a ≤ i := by
  by_cases hdN : d ≤ N
  · obtain ⟨a, ha⟩ := hpw.1
    obtain ⟨h1, h2⟩ := hpw.2.1 hdN
    rw [ha] at h1 h2
    refine ⟨a, ha, ?_⟩
    by_contra hgt
    have hia : i + 1 ≤ a := by omega
    have hpow := Nat.mul_le_mul_right d (Nat.pow_le_pow_right (by norm_num : 0 < 2) hia)
    have e : 2 ^ (i + 1) * d = 2 * (2 ^ i * d) := by rw [pow_succ]; ring
    rw [e] at hpow
    omega
  · have hp2 : pw = 2 := hpw.2.2 (not_le.mp hdN)
    exact ⟨1, by rw [hp2]; norm_num, hi⟩

theorem advLim_le_best (N : ℕ) (F : List ℕ) (best : ℕ) : ∀ (k t : ℕ), advLim N F best k t ≤ best
  | 0, t => by unfold advLim; rw [minN_eq]; exact min_le_left _ _
  | k + 1, t => by
    unfold advLim; dsimp only
    cases hb : Nat.ble best (Nat.sub t 1)
    · rw [cond_false]
      cases (Nat.blt (Nat.sub t 1) N || (memB (Nat.sub t 1) F || comp (Nat.sub t 1)))
      · rw [cond_false]; exact le_of_lt (ble_false.mp hb)
      · rw [cond_true]; exact advLim_le_best N F best k _
    · rw [cond_true]

theorem advLim_le {N q w : ℕ} {F : List ℕ} (hq : q.Prime) (hNq : N ≤ q) (hqF : q ∉ F) (best : ℕ) :
    ∀ (k a i : ℕ), q + 1 = 2 ^ i * w → a ≤ i → advLim N F best k (2 ^ a * w) ≤ q
  | 0, a, i, hq1, hai => by
    unfold advLim; rw [minN_eq]
    have := Nat.mul_le_mul_right w (Nat.pow_le_pow_right (by norm_num : 0 < 2) hai)
    exact le_trans (min_le_right _ _) (by change 2 ^ a * w - 1 ≤ q; omega)
  | k + 1, a, i, hq1, hai => by
    have hle : 2 ^ a * w ≤ q + 1 := hq1 ▸ Nat.mul_le_mul_right w (Nat.pow_le_pow_right (by norm_num : 0 < 2) hai)
    unfold advLim; dsimp only
    cases hlim : Nat.ble best (Nat.sub (2 ^ a * w) 1)
    · rw [cond_false]
      cases hskip : (Nat.blt (Nat.sub (2 ^ a * w) 1) N || (memB (Nat.sub (2 ^ a * w) 1) F || comp (Nat.sub (2 ^ a * w) 1)))
      · rw [cond_false]; change 2 ^ a * w - 1 ≤ q; omega
      · rw [cond_true]
        have hne : Nat.sub (2 ^ a * w) 1 ≠ q := by
          intro heq
          have hmF : memB q F = false := by
            cases hmb : memB q F
            · rfl
            · exact absurd ((memB_iff q F).mp hmb) hqF
          rw [heq, blt_false.mpr hNq, hmF, not_comp hq] at hskip
          simp at hskip
        have hlt : a < i := by
          by_contra hge
          have hai' : a = i := by omega
          subst hai'
          exact hne (by change 2 ^ a * w - 1 = q; omega)
        have he : Nat.mul 2 (2 ^ a * w) = 2 ^ (a + 1) * w := by
          change 2 * (2 ^ a * w) = 2 ^ (a + 1) * w; rw [pow_succ]; ring
        rw [he]
        exact advLim_le hq hNq hqF best k (a + 1) i hq1 (by omega)
    · rw [cond_true]
      have h1 : best ≤ Nat.sub (2 ^ a * w) 1 := Nat.le_of_ble_eq_true hlim
      have h2 : Nat.sub (2 ^ a * w) 1 ≤ q := by change 2 ^ a * w - 1 ≤ q; omega
      exact le_trans h1 h2

theorem dfsAsc_le_best (N : ℕ) (F : List ℕ) (kadv : ℕ) :
    ∀ (gtAsc : List (ℕ × ℕ)) (d pw best : ℕ), dfsAsc N F kadv gtAsc d pw best ≤ best
  | [], _, _, best => le_rfl
  | e :: t, d, pw, best => by
    unfold dfsAsc; dsimp only
    cases Nat.ble best (Nat.sub (Nat.mul 2 (Nat.mul e.1 d)) 1)
    · rw [cond_false]
      exact le_trans (dfsAsc_le_best N F kadv t d pw _)
        (le_trans (dfsAsc_le_best N F kadv t (Nat.mul e.1 d) _ _) (advLim_le_best N F best kadv _))
    · rw [cond_true]

theorem dfsAsc_le {N q : ℕ} {F : List ℕ} (hq : q.Prime) (hNq : N ≤ q) (hqF : q ∉ F) (kadv : ℕ) :
    ∀ (gtAsc : List (ℕ × ℕ)),
      gtAsc.Pairwise (fun a b => a.1 < b.1) →
      (∀ e ∈ gtAsc, 1 ≤ e.1 ∧ ∃ k, e.2 = 2 ^ k ∧ e.2 ≤ e.1 ∧ e.1 < 2 * e.2) →
      ∀ (d pw best i r : ℕ),
        PwOk N d pw → 1 ≤ i → r ≠ 1 →
        (∀ p : ℕ, p.Prime → ¬ p * p ∣ r) →
        (∀ p : ℕ, p.Prime → p ∣ r → p ∈ gtAsc.map Prod.fst) →
        q + 1 = 2 ^ i * (d * r) →
        dfsAsc N F kadv gtAsc d pw best ≤ q
  | [], _, _, _, _, _, _, r, _, _, hr1, _, hmem, _ => by
    obtain ⟨p, hp, hpr⟩ := Nat.exists_prime_and_dvd hr1
    exact absurd (hmem p hp hpr) (by simp)
  | e :: t, hpw_asc, hgt, d, pw, best, i, r, hpw_d, hi, hr1, hsq, hmem, hq1 => by
    obtain ⟨he_lt, ht_asc⟩ := List.pairwise_cons.mp hpw_asc
    have he := hgt e List.mem_cons_self
    have ht : ∀ x ∈ t, 1 ≤ x.1 ∧ ∃ k, x.2 = 2 ^ k ∧ x.2 ≤ x.1 ∧ x.1 < 2 * x.2 :=
      fun x hx => hgt x (List.mem_cons_of_mem _ hx)
    have hr0 : 0 < r := by
      rcases Nat.eq_zero_or_pos r with rfl | h0
      · rw [mul_zero, mul_zero] at hq1; omega
      · exact h0
    have he_le_r : e.1 ≤ r := by
      obtain ⟨p, hp, hpr⟩ := Nat.exists_prime_and_dvd hr1
      have hpm := hmem p hp hpr
      rw [List.map_cons, List.mem_cons] at hpm
      have hep : e.1 ≤ p := by
        rcases hpm with rfl | hpt
        · exact le_rfl
        · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hpt
          exact le_of_lt (he_lt u hu)
      exact le_trans hep (Nat.le_of_dvd hr0 hpr)
    have h2nd : 2 * (e.1 * d) ≤ q + 1 := by
      rw [hq1]
      have h2i : 2 ≤ 2 ^ i := by
        have := Nat.pow_le_pow_right (by norm_num : 0 < 2) hi; simpa using this
      have h1 : e.1 * d ≤ d * r := by rw [mul_comm e.1 d]; exact Nat.mul_le_mul_left d he_le_r
      exact Nat.mul_le_mul h2i h1
    unfold dfsAsc; dsimp only
    cases hb : Nat.ble best (Nat.sub (Nat.mul 2 (Nat.mul e.1 d)) 1)
    · rw [cond_false]
      obtain ⟨ke, hke, hke1, hke2⟩ := he.2
      have hpw_nd : PwOk N (e.1 * d) (cond (Nat.ble (Nat.mul e.1 d) N) (stepP N (Nat.mul e.1 d) e.2 pw) 2) :=
        pwOk_step hpw_d he.1 hke hke1 hke2
      set npw := cond (Nat.ble (Nat.mul e.1 d) N) (stepP N (Nat.mul e.1 d) e.2 pw) 2
      set b1 := advLim N F best kadv (Nat.mul npw (Nat.mul e.1 d))
      set b2 := dfsAsc N F kadv t (Nat.mul e.1 d) npw b1
      have hres_le_b2 : dfsAsc N F kadv t d pw b2 ≤ b2 := dfsAsc_le_best N F kadv t d pw b2
      have hb2_le_b1 : b2 ≤ b1 := dfsAsc_le_best N F kadv t (Nat.mul e.1 d) npw b1
      by_cases her : e.1 ∣ r
      · obtain ⟨r', rfl⟩ := her
        rcases eq_or_ne r' 1 with rfl | hr'1
        · rw [mul_one] at hq1
          have hq1' : q + 1 = 2 ^ i * (e.1 * d) := by rw [hq1]; ring
          obtain ⟨a, ha, hai⟩ := pwOk_to_pow hpw_nd hi hNq hq1'
          have hb1_le : b1 ≤ q := by
            change advLim N F best kadv (npw * (e.1 * d)) ≤ q
            rw [ha]
            exact advLim_le hq hNq hqF best kadv a i hq1' hai
          exact le_trans hres_le_b2 (le_trans hb2_le_b1 hb1_le)
        · have hq1' : q + 1 = 2 ^ i * ((e.1 * d) * r') := by rw [hq1]; ring
          have hsq' : ∀ p : ℕ, p.Prime → ¬ p * p ∣ r' := fun p hp hpp =>
            hsq p hp (Dvd.dvd.mul_left hpp e.1)
          have hmem' : ∀ p : ℕ, p.Prime → p ∣ r' → p ∈ t.map Prod.fst := fun p hp hpr' => by
            have hpm := hmem p hp (Dvd.dvd.mul_left hpr' e.1)
            rw [List.map_cons, List.mem_cons] at hpm
            rcases hpm with rfl | hpt
            · exact absurd (Nat.mul_dvd_mul_left e.1 hpr') (hsq e.1 hp)
            · exact hpt
          have hb2_le : b2 ≤ q :=
            dfsAsc_le hq hNq hqF kadv t ht_asc ht (e.1 * d) npw b1 i r' hpw_nd hi hr'1 hsq' hmem' hq1'
          exact le_trans hres_le_b2 hb2_le
      · have hmem' : ∀ p : ℕ, p.Prime → p ∣ r → p ∈ t.map Prod.fst := fun p hp hpr => by
          have hpm := hmem p hp hpr
          rw [List.map_cons, List.mem_cons] at hpm
          rcases hpm with rfl | hpt
          · exact absurd hpr her
          · exact hpt
        exact dfsAsc_le hq hNq hqF kadv t ht_asc ht d pw b2 i r hpw_d hi hr1 hsq hmem' hq1
    · rw [cond_true]
      have h1 : best ≤ Nat.sub (Nat.mul 2 (Nat.mul e.1 d)) 1 := Nat.le_of_ble_eq_true hb
      change best ≤ 2 * (e.1 * d) - 1 at h1
      omega

theorem minChildJ_le_best (N : ℕ) (F : List ℕ) (kadv : ℕ) (gtAsc : List (ℕ × ℕ)) :
    ∀ (rem w pw best : ℕ), minChildJ N F kadv gtAsc rem w pw best ≤ best
  | 0, _, _, best => le_rfl
  | rem + 1, w, pw, best => by
    unfold minChildJ; dsimp only
    cases Nat.ble best (Nat.sub (Nat.mul 2 w) 1)
    · rw [cond_false]
      exact le_trans (minChildJ_le_best N F kadv gtAsc rem _ _ _)
        (le_trans (dfsAsc_le_best N F kadv gtAsc w pw _) (advLim_le_best N F best kadv _))
    · rw [cond_true]

theorem minChildJ_le {N q : ℕ} {F : List ℕ} (hq : q.Prime) (hNq : N ≤ q) (hqF : q ∉ F)
    (kadv : ℕ) (gtAsc : List (ℕ × ℕ))
    (h_asc : gtAsc.Pairwise (fun a b => a.1 < b.1))
    (hgt : ∀ e ∈ gtAsc, 1 ≤ e.1 ∧ ∃ k, e.2 = 2 ^ k ∧ e.2 ≤ e.1 ∧ e.1 < 2 * e.2) :
    ∀ (rem w pw best j i r : ℕ),
      PwOk N w pw → 1 ≤ i → j < rem →
      (∀ p : ℕ, p.Prime → ¬ p * p ∣ r) →
      (∀ p : ℕ, p.Prime → p ∣ r → p ∈ gtAsc.map Prod.fst) →
      q + 1 = 2 ^ i * (3 ^ j * w * r) →
      minChildJ N F kadv gtAsc rem w pw best ≤ q
  | 0, _, _, _, _, _, _, _, _, hj, _, _, _ => absurd hj (Nat.not_lt_zero _)
  | rem + 1, w, pw, best, j, i, r, hpw_w, hi, hj, hsq, hmem, hq1 => by
    have hr0 : 0 < r := by
      rcases Nat.eq_zero_or_pos r with rfl | h0
      · rw [mul_zero, mul_zero] at hq1; omega
      · exact h0
    have h2w : 2 * w ≤ q + 1 := by
      rw [hq1]
      have h2i : 2 ≤ 2 ^ i := by
        have := Nat.pow_le_pow_right (by norm_num : 0 < 2) hi; simpa using this
      have h3j : 1 ≤ 3 ^ j := Nat.one_le_pow j 3 (by norm_num)
      have h1 : w ≤ 3 ^ j * w * r :=
        le_trans (Nat.le_mul_of_pos_left w h3j) (Nat.le_mul_of_pos_right _ hr0)
      exact Nat.mul_le_mul h2i h1
    unfold minChildJ; dsimp only
    cases hb : Nat.ble best (Nat.sub (Nat.mul 2 w) 1)
    · rw [cond_false]
      set b0 := advLim N F best kadv (Nat.mul pw w)
      set b1 := dfsAsc N F kadv gtAsc w pw b0
      have hpw3 : PwOk N (3 * w) (cond (Nat.ble (Nat.mul 3 w) N) (stepP N (Nat.mul 3 w) 2 pw) 2) :=
        pwOk_step hpw_w (by norm_num) (k := 1) (by norm_num) (by norm_num) (by norm_num)
      rcases j with _ | j
      · rw [pow_zero, one_mul] at hq1
        rcases eq_or_ne r 1 with rfl | hr1
        · rw [mul_one] at hq1
          obtain ⟨a, ha, hai⟩ := pwOk_to_pow hpw_w hi hNq hq1
          have hb0_le : b0 ≤ q := by
            change advLim N F best kadv (pw * w) ≤ q
            rw [ha]; exact advLim_le hq hNq hqF best kadv a i hq1 hai
          exact le_trans (minChildJ_le_best N F kadv gtAsc rem _ _ _)
            (le_trans (dfsAsc_le_best N F kadv gtAsc w pw b0) hb0_le)
        · have hb1_le : b1 ≤ q :=
            dfsAsc_le hq hNq hqF kadv gtAsc h_asc hgt w pw b0 i r hpw_w hi hr1 hsq hmem hq1
          exact le_trans (minChildJ_le_best N F kadv gtAsc rem _ _ _) hb1_le
      · have hq1' : q + 1 = 2 ^ i * (3 ^ j * (3 * w) * r) := by rw [hq1, pow_succ]; ring
        exact minChildJ_le hq hNq hqF kadv gtAsc h_asc hgt rem (3 * w) _ b1 j i r hpw3 hi (by omega) hsq hmem hq1'
    · rw [cond_true]
      have h1 : best ≤ Nat.sub (Nat.mul 2 w) 1 := Nat.le_of_ble_eq_true hb
      change best ≤ 2 * w - 1 at h1
      omega

theorem minChildRoot_ge_N (N PN led kadv : ℕ) (F : List ℕ) (e : ℕ × ℕ) (gtAsc : List (ℕ × ℕ)) :
    N ≤ minChildRoot N PN led kadv F e gtAsc := by
  unfold minChildRoot; dsimp only; rw [maxN_eq]; exact le_max_left _ _

theorem minChildRoot_le {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X F : List ℕ} {OQ : List (ℕ × ℕ)}
    {S Pi N PN k : ℕ} (b : Base P X F OQ S Pi) (hcl : ∀ p ∈ P, p < N → p ∈ X)
    (hPN : PN = 2 ^ k) (hPN1 : PN ≤ N) (hPN2 : N < 2 * PN)
    {e : ℕ × ℕ} (heOQ : e ∈ OQ) {gtAsc : List (ℕ × ℕ)}
    (h_asc : gtAsc.Pairwise (fun a b => a.1 < b.1))
    (hgt_sub : ∀ u ∈ gtAsc, u ∈ OQ)
    (hgt_all : ∀ u ∈ OQ, e.1 < u.1 → u ∈ gtAsc)
    {q : ℕ} (hq : q ∈ P) (hqX : q ∉ X) (hNq : N ≤ q)
    (hcq : e.1 ∣ q + 1)
    (hmin : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ≠ 3 → c' ∣ q + 1 → e.1 ≤ c')
    (kadv : ℕ) :
    minChildRoot N PN (ledgerLeftA S) kadv F e gtAsc ≤ q := by
  have hcP : e.1 ∈ P := b.xP e.1 (b.oq e heOQ).1
  have hc : e.1.Prime := (C.hP e.1 hcP).1
  have hc2 : e.1 ≠ 2 := (C.hP e.1 hcP).2
  have hc3 : e.1 ≠ 3 := fun h => C.hz (h ▸ hcP)
  have hqp := (C.hP q hq).1
  have hq2 := (C.hP q hq).2
  have hqF : q ∉ F := fun hm => hqX (b.fX q hm)
  have hqodd : q % 2 = 1 := by rcases hqp.eq_two_or_odd with h | h; exact absurd h hq2; exact h
  obtain ⟨i, u, hu, hiu⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := q + 1) (by omega) 2 (by norm_num)
  have hu0 : u ≠ 0 := by rintro rfl; rw [mul_zero] at hiu; omega
  obtain ⟨j, d, hd, hjd⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := u) hu0 3 (by norm_num)
  have hi1 : 1 ≤ i := by
    by_contra hi; have hi0 : i = 0 := by omega
    rw [hi0, pow_zero, one_mul] at hiu; exact hu ⟨(q + 1) / 2, by omega⟩
  have hcd : e.1 ∣ d := by
    have hcop2 : Nat.Coprime e.1 (2 ^ i) := (hc.coprime_iff_not_dvd.mpr fun h =>
      hc2 ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_two).mp h)).pow_right i
    have hcop3 : Nat.Coprime e.1 (3 ^ j) := (hc.coprime_iff_not_dvd.mpr fun h =>
      hc3 ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_three).mp h)).pow_right j
    have hcu : e.1 ∣ u := hcop2.dvd_of_dvd_mul_left (hiu ▸ hcq)
    exact hcop3.dvd_of_dvd_mul_left (hjd ▸ hcu)
  obtain ⟨r, rfl⟩ := hcd
  have hq1 : q + 1 = 2 ^ i * (3 ^ j * e.1 * r) := by rw [hiu, hjd]; ring
  have hr0 : 0 < r := by
    rcases Nat.eq_zero_or_pos r with rfl | h0
    · rw [mul_zero, mul_zero] at hq1; omega
    · exact h0
  have hjle : j ≤ ledgerLeftA S := by
    refine ledger_spec fun h8 => ?_
    have hjdvd : 3 ^ j ∣ q + 1 := ⟨2 ^ i * (e.1 * r), by rw [hq1]; ring⟩
    have h4 := prod_mul_dvd b.xP b.nd (T := {q}) (Finset.singleton_subset_iff.mpr hq)
      (fun p hp => (Finset.mem_singleton.mp hp) ▸ hqX)
    rw [Finset.prod_singleton, ← b.hS] at h4
    exact C.led (h8.trans ((Nat.mul_dvd_mul_right hjdvd S).trans h4))
  unfold minChildRoot; dsimp only
  rw [maxN_eq]
  refine max_le hNq ?_
  by_cases hbig : ∃ p' : ℕ, p'.Prime ∧ p' ∣ r ∧ N ≤ p'
  · obtain ⟨p', _, hp'r, hNp'⟩ := hbig
    have hp'le : N ≤ r := le_trans hNp' (Nat.le_of_dvd hr0 hp'r)
    have h2i : 2 ≤ 2 ^ i := by
      have := Nat.pow_le_pow_right (by norm_num : 0 < 2) hi1; simpa using this
    have h3j : 1 ≤ 3 ^ j := Nat.one_le_pow j 3 (by norm_num)
    have hprod : 2 * e.1 * N ≤ q + 1 := by
      rw [hq1]
      have h1 : e.1 * N ≤ 3 ^ j * e.1 * r :=
        Nat.mul_le_mul (Nat.le_mul_of_pos_left e.1 h3j) hp'le
      calc 2 * e.1 * N = 2 * (e.1 * N) := by ring
        _ ≤ 2 ^ i * (3 ^ j * e.1 * r) := Nat.mul_le_mul h2i h1
    exact le_trans (minChildJ_le_best N F kadv gtAsc _ _ _ _)
      (by change 2 * e.1 * N - 1 ≤ q; omega)
  · push Not at hbig
    obtain ⟨ke, hke, hke1, hke2⟩ := (b.oq e heOQ).2
    have hpw0 : PwOk N e.1 (cond (Nat.ble e.1 N) (stepP N e.1 e.2 (Nat.mul 2 PN)) 2) := by
      have hstep := pwOk_step (pwOk_one hPN hPN1 hPN2) hc.one_le hke hke1 hke2
      change PwOk N (e.1 * 1) (cond (Nat.ble (e.1 * 1) N) (stepP N (e.1 * 1) e.2 (Nat.mul 2 PN)) 2) at hstep
      simpa only [mul_one] using hstep
    have hgt_ok : ∀ u ∈ gtAsc, 1 ≤ u.1 ∧ ∃ k', u.2 = 2 ^ k' ∧ u.2 ≤ u.1 ∧ u.1 < 2 * u.2 :=
      fun u hu => ⟨(C.hP u.1 (b.xP u.1 (b.oq u (hgt_sub u hu)).1)).1.one_le, (b.oq u (hgt_sub u hu)).2⟩
    have hsq_r : ∀ p' : ℕ, p'.Prime → ¬ p' * p' ∣ r := fun p' hp' hpp => by
      have hp'2 : p' ≠ 2 := fun h2 => hu (by rw [hjd]; exact ((Dvd.intro p' rfl : p' ∣ p' * p').trans hpp).mul_left _ |>.mul_left _ |> fun h => h2 ▸ h)
      have hp'3 : p' ≠ 3 := fun h3 => hd (by exact ((Dvd.intro p' rfl : p' ∣ p' * p').trans hpp).mul_left _ |> fun h => h3 ▸ h)
      have hppq : p' * p' ∣ q + 1 := ⟨2 ^ i * 3 ^ j * e.1 * (r / (p' * p')), by
        rw [hq1]; have := Nat.mul_div_cancel' hpp
        calc 2 ^ i * (3 ^ j * e.1 * r) = 2 ^ i * (3 ^ j * e.1 * (p' * p' * (r / (p' * p')))) := by rw [this]
          _ = p' * p' * (2 ^ i * 3 ^ j * e.1 * (r / (p' * p'))) := by ring⟩
      exact C.s6 p' hp' hp'2 hp'3 q hq hppq
    have hmem_r : ∀ p' : ℕ, p'.Prime → p' ∣ r → p' ∈ gtAsc.map Prod.fst := fun p' hp' hp'r => by
      have hp'2 : p' ≠ 2 := fun h2 => hu (by rw [hjd]; exact (h2 ▸ hp'r).mul_left _ |>.mul_left _)
      have hp'3 : p' ≠ 3 := fun h3 => hd ((h3 ▸ hp'r).mul_left _)
      have hp'q : p' ∣ q + 1 := ⟨2 ^ i * 3 ^ j * e.1 * (r / p'), by
        rw [hq1]; have := Nat.mul_div_cancel' hp'r
        calc 2 ^ i * (3 ^ j * e.1 * r) = 2 ^ i * (3 ^ j * e.1 * (p' * (r / p'))) := by rw [this]
          _ = p' * (2 ^ i * 3 ^ j * e.1 * (r / p')) := by ring⟩
      have hp'ne : p' ≠ e.1 := fun heq => by
        apply C.s6 e.1 hc hc2 hc3 q hq
        obtain ⟨r', rr'⟩ := heq ▸ hp'r
        exact ⟨2 ^ i * 3 ^ j * r', by rw [hq1, rr']; ring⟩
      have hcp' : e.1 < p' := lt_of_le_of_ne (hmin p' hp' hp'2 hp'3 hp'q) (Ne.symm hp'ne)
      have hp'P : p' ∈ P := C.s1 p' hp' hp'2 hp'3 q hq hp'q
      have hp'X : p' ∈ X := hcl p' hp'P (hbig p' hp' hp'r)
      have hp'op : p' ∈ opens X := mem_opens_iff.mpr ⟨hp'X,
        isClosed_false.mpr ⟨fun h => C.hc547 q hq (h ▸ hp'q), fun h => C.hc257 q hq (h ▸ hp'q)⟩,
        fun x hx hpx => hqX ((C.s3 p' hp' hp'2 hp'3 q hq x (b.xP x hx) hp'q hpx) ▸ hx)⟩
      obtain ⟨u, huOQ, hup'⟩ := b.op p' hp'op
      exact List.mem_map.mpr ⟨u, hgt_all u huOQ (hup'.symm ▸ hcp'), hup'⟩
    exact minChildJ_le hqp hNq hqF kadv gtAsc h_asc hgt_ok (Nat.succ (ledgerLeftA S)) e.1 _ _ j i r
      hpw0 hi1 (by omega) hsq_r hmem_r hq1

theorem minP23J_le_best (N : ℕ) (F : List ℕ) (kadv : ℕ) :
    ∀ (rem w pw best : ℕ), minP23J N F kadv rem w pw best ≤ best
  | 0, _, _, best => le_rfl
  | rem + 1, w, pw, best => by
    unfold minP23J; dsimp only
    exact le_trans (minP23J_le_best N F kadv rem _ _ _) (advLim_le_best N F best kadv _)

theorem minP23J_le {N q : ℕ} {F : List ℕ} (hq : q.Prime) (hNq : N ≤ q) (hqF : q ∉ F) (kadv : ℕ) :
    ∀ (rem w pw best j i : ℕ), PwOk N w pw → 1 ≤ i → j < rem →
      q + 1 = 2 ^ i * (3 ^ j * w) →
      minP23J N F kadv rem w pw best ≤ q
  | 0, _, _, _, _, _, _, _, hj, _ => absurd hj (Nat.not_lt_zero _)
  | rem + 1, w, pw, best, j, i, hpw_w, hi, hj, hq1 => by
    unfold minP23J; dsimp only
    have hpw3 : PwOk N (3 * w) (cond (Nat.ble (Nat.mul 3 w) N) (stepP N (Nat.mul 3 w) 2 pw) 2) :=
      pwOk_step hpw_w (by norm_num) (k := 1) (by norm_num) (by norm_num) (by norm_num)
    rcases j with _ | j
    · rw [pow_zero, one_mul] at hq1
      obtain ⟨a, ha, hai⟩ := pwOk_to_pow hpw_w hi hNq hq1
      have hb1 : advLim N F best kadv (Nat.mul pw w) ≤ q := by
        change advLim N F best kadv (pw * w) ≤ q
        rw [ha]; exact advLim_le hq hNq hqF best kadv a i hq1 hai
      exact le_trans (minP23J_le_best N F kadv rem _ _ _) hb1
    · have hq1' : q + 1 = 2 ^ i * (3 ^ j * (3 * w)) := by rw [hq1, pow_succ]; ring
      exact minP23J_le hq hNq hqF kadv rem (3 * w) _ _ j i hpw3 hi (by omega) hq1'

theorem minP23_ge_N (N PN led kadv : ℕ) (F : List ℕ) : N ≤ minP23 N PN led kadv F := by
  unfold minP23; dsimp only; rw [maxN_eq]; exact le_max_left _ _

theorem minP23_le {N PN k led kadv q i j : ℕ} {F : List ℕ}
    (hPN : PN = 2 ^ k) (hPN1 : PN ≤ N) (hPN2 : N < 2 * PN)
    (hq : q.Prime) (hNq : N ≤ q) (hqF : q ∉ F)
    (hi : 1 ≤ i) (hj1 : 1 ≤ j) (hjle : j ≤ led) (hq1 : q + 1 = 2 ^ i * 3 ^ j) :
    minP23 N PN led kadv F ≤ q := by
  unfold minP23; dsimp only
  rw [maxN_eq]
  refine max_le hNq ?_
  have hpw0 : PwOk N 3 (cond (Nat.ble 3 N) (stepP N 3 2 (Nat.mul 2 PN)) 2) := by
    have hstep := pwOk_step (pwOk_one hPN hPN1 hPN2) (c := 3) (pc := 2) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    change PwOk N (3 * 1) (cond (Nat.ble (3 * 1) N) (stepP N (3 * 1) 2 (Nat.mul 2 PN)) 2) at hstep
    simpa only [mul_one] using hstep
  have hq1' : q + 1 = 2 ^ i * (3 ^ (j - 1) * 3) := by
    rw [hq1]
    have : 3 ^ j = 3 ^ (j - 1) * 3 := by
      cases j with
      | zero => omega
      | succ j' => simp [pow_succ]
    rw [this]
  exact minP23J_le hq hNq hqF kadv led 3 _ BIG (j - 1) i hpw0 hi (by omega) hq1'

-- Connecting mulOpens and lowOkMode to rational inequalities

theorem prevAsc_props {OQall prevAsc t : List (ℕ × ℕ)} {e : ℕ × ℕ}
    (hdesc : OQall.Pairwise (fun a b => b.1 < a.1))
    (heq : OQall = prevAsc.reverse ++ e :: t) :
    prevAsc.Pairwise (fun a b => a.1 < b.1) ∧
    (∀ u ∈ prevAsc, u ∈ OQall) ∧
    (∀ u ∈ OQall, e.1 < u.1 → u ∈ prevAsc) := by
  rw [heq] at hdesc
  have h1 := List.pairwise_append.mp hdesc
  have hrev_asc : prevAsc.Pairwise (fun a b => a.1 < b.1) := by
    have hr := List.pairwise_reverse.mpr h1.1
    simpa only [List.reverse_reverse] using hr
  have hsub : ∀ u ∈ prevAsc, u ∈ OQall := fun u hu => by
    rw [heq]; exact List.mem_append_left _ (List.mem_reverse.mpr hu)
  have hall : ∀ u ∈ OQall, e.1 < u.1 → u ∈ prevAsc := fun u hu heu => by
    rw [heq, List.mem_append] at hu
    rcases hu with hpre | ht
    · exact List.mem_reverse.mp hpre
    · rcases List.mem_cons.mp ht with rfl | ht'
      · omega
      · have hlt := (List.pairwise_cons.mp h1.2.1).1 u ht'
        omega
  exact ⟨hrev_asc, hsub, hall⟩

-- Compute the exact rational product produced by `mulOpens` on `(t, prevAsc)`:
noncomputable def mulOpensProd (N PN led kadv : ℕ) (F : List ℕ) :
    List (ℕ × ℕ) → List (ℕ × ℕ) → ℚ
  | [], _ => 1
  | e :: t, prevAsc =>
    let mc := minChildRoot N PN led kadv F e prevAsc
    ((((mc : ℕ) : ℚ) + 1) / (((mc : ℕ) : ℚ) - 1)) * mulOpensProd N PN led kadv F t (e :: prevAsc)

theorem mulOpensProd_pos (N PN led kadv : ℕ) (F : List ℕ) (hN5 : 5 ≤ N) :
    ∀ t prevAsc, (1 : ℚ) ≤ mulOpensProd N PN led kadv F t prevAsc
  | [], _ => le_rfl
  | e :: t, prevAsc => by
    unfold mulOpensProd; dsimp only
    have hmc5 : 5 ≤ minChildRoot N PN led kadv F e prevAsc :=
      le_trans hN5 (minChildRoot_ge_N N PN led kadv F e prevAsc)
    have hmcQ : (5 : ℚ) ≤ minChildRoot N PN led kadv F e prevAsc := by exact_mod_cast hmc5
    have hf1 : (1 : ℚ) ≤ (((minChildRoot N PN led kadv F e prevAsc : ℕ) : ℚ) + 1) /
        (((minChildRoot N PN led kadv F e prevAsc : ℕ) : ℚ) - 1) := by
      rw [le_div_iff₀ (by linarith)]; linarith
    exact one_le_mul_of_one_le_of_one_le hf1 (mulOpensProd_pos N PN led kadv F hN5 t (e :: prevAsc))

theorem mulOpens_lt_one (N PN led kadv : ℕ) (F : List ℕ) (hN5 : 5 ≤ N) :
    ∀ (t prevAsc : List (ℕ × ℕ)) (num den : ℕ),
      0 < den →
      mulOpens N PN led kadv F t prevAsc num den = true →
      ((num : ℚ) / (den : ℚ)) * mulOpensProd N PN led kadv F t prevAsc *
        (if led = 0 then 1
         else (((minP23 N PN led kadv F : ℕ) : ℚ) + 1) ^ led /
           (((minP23 N PN led kadv F : ℕ) : ℚ) - 1) ^ led) < 1
  | [], prevAsc, num, den, hden, hchk => by
    unfold mulOpens at hchk
    unfold mulOpensProd
    rw [mul_one]
    have hdenQ : (0 : ℚ) < den := by exact_mod_cast hden
    cases hl0 : Nat.beq led 0
    · rw [hl0, cond_false] at hchk; dsimp only at hchk
      have hne0 : led ≠ 0 := beq_false_iff.mp hl0
      rw [if_neg hne0]
      set q0 := minP23 N PN led kadv F
      have hq0_5 : 5 ≤ q0 := le_trans hN5 (minP23_ge_N N PN led kadv F)
      have hq0Q : (5 : ℚ) ≤ q0 := by exact_mod_cast hq0_5
      have hlt_nat : num * (q0 + 1) ^ led < den * (q0 - 1) ^ led := Nat.blt_eq.mp hchk
      have hlt_q : (num : ℚ) * ((q0 : ℚ) + 1) ^ led < (den : ℚ) * ((q0 : ℚ) - 1) ^ led := by
        have h := (Nat.cast_lt (α := ℚ)).mpr hlt_nat
        push_cast at h
        have hsub : ((q0 - 1 : ℕ) : ℚ) = (q0 : ℚ) - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
        rw [hsub] at h; exact h
      have hpow_pos : (0 : ℚ) < ((q0 : ℚ) - 1) ^ led := pow_pos (by linarith) _
      rw [div_mul_div_comm, div_lt_one (mul_pos hdenQ hpow_pos)]
      exact hlt_q
    · rw [hl0, cond_true] at hchk
      have heq0 : led = 0 := Nat.eq_of_beq_eq_true hl0
      rw [if_pos heq0, mul_one, div_lt_one hdenQ]
      exact_mod_cast Nat.blt_eq.mp hchk
  | e :: t, prevAsc, num, den, hden, hchk => by
    unfold mulOpens at hchk; dsimp only at hchk
    set mc := minChildRoot N PN led kadv F e prevAsc
    have hmc5 : 5 ≤ mc := le_trans hN5 (minChildRoot_ge_N N PN led kadv F e prevAsc)
    have hden' : 0 < Nat.mul den (Nat.sub mc 1) := by change 0 < den * (mc - 1); exact Nat.mul_pos hden (by omega)
    have ih := mulOpens_lt_one N PN led kadv F hN5 t (e :: prevAsc) (Nat.mul num (Nat.succ mc)) (Nat.mul den (Nat.sub mc 1)) hden' hchk
    unfold mulOpensProd; dsimp only
    have hsub : ((Nat.sub mc 1 : ℕ) : ℚ) = (mc : ℚ) - 1 := by
      change ((mc - 1 : ℕ) : ℚ) = (mc : ℚ) - 1; rw [Nat.cast_sub (by omega)]; norm_num
    have hdenQ : (0 : ℚ) < den := by exact_mod_cast hden
    have hmcQ : (5 : ℚ) ≤ mc := by exact_mod_cast hmc5
    have hmc1 : (0 : ℚ) < (mc : ℚ) - 1 := by linarith
    have heq : ((Nat.mul num (Nat.succ mc) : ℕ) : ℚ) / ((Nat.mul den (Nat.sub mc 1) : ℕ) : ℚ) =
        ((num : ℚ) / (den : ℚ)) * (((mc : ℚ) + 1) / ((mc : ℚ) - 1)) := by
      change ((num * Nat.succ mc : ℕ) : ℚ) / ((den * Nat.sub mc 1 : ℕ) : ℚ) = _
      push_cast; rw [hsub]; field_simp
    rw [heq] at ih
    linarith

theorem prod_RA_le_mulOpensProd {N PN led kadv : ℕ} {F : List ℕ} {OQall : List (ℕ × ℕ)}
    (hN5 : 5 ≤ N) (hdesc : OQall.Pairwise (fun a b => b.1 < a.1))
    {g : ℕ → ℕ} :
    ∀ (t prevAsc : List (ℕ × ℕ)) (S : Finset ℕ),
      OQall = prevAsc.reverse ++ t →
      Set.InjOn g (S : Set ℕ) →
      (∀ q ∈ S, 2 ≤ q) →
      (∀ q ∈ S, ∃ e ∈ t, g q = e.1 ∧
        ∀ gt, gt.Pairwise (fun a b => a.1 < b.1) →
          (∀ u ∈ gt, u ∈ OQall) → (∀ u ∈ OQall, e.1 < u.1 → u ∈ gt) →
          minChildRoot N PN led kadv F e gt ≤ q) →
      ∏ q ∈ S, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ mulOpensProd N PN led kadv F t prevAsc
  | [], _, S, _, _, _, hS => by
    have hSe : S = ∅ := by
      ext q; simp only [Finset.notMem_empty, iff_false]
      intro hq; obtain ⟨_, he, _⟩ := hS q hq; exact List.not_mem_nil he
    rw [hSe, Finset.prod_empty]; exact le_rfl
  | e :: t, prevAsc, S, heq, hinj, hq2, hS => by
    classical
    unfold mulOpensProd; dsimp only
    set mc := minChildRoot N PN led kadv F e prevAsc
    have hmc5 : 5 ≤ mc := le_trans hN5 (minChildRoot_ge_N N PN led kadv F e prevAsc)
    have hmcQ : (5 : ℚ) ≤ mc := by exact_mod_cast hmc5
    have hf1 : (1 : ℚ) ≤ (((mc : ℕ) : ℚ) + 1) / (((mc : ℕ) : ℚ) - 1) := by
      rw [le_div_iff₀ (by linarith)]; linarith
    obtain ⟨h_asc, h_sub, h_all⟩ := prevAsc_props hdesc heq
    have heq' : OQall = (e :: prevAsc).reverse ++ t := by
      rw [List.reverse_cons, List.append_assoc, List.singleton_append]; exact heq
    have hno_dup : ∀ u ∈ t, u.1 ≠ e.1 := fun u hu => by
      rw [heq] at hdesc
      have hlt := (List.pairwise_cons.mp (List.pairwise_append.mp hdesc).2.1).1 u hu
      omega
    set Se := S.filter (fun q => g q = e.1)
    set St := S.filter (fun q => ¬ g q = e.1)
    have hsplit := Finset.prod_filter_mul_prod_filter_not S (fun q => g q = e.1)
      (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1))
    have hSt : ∏ q ∈ St, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ mulOpensProd N PN led kadv F t (e :: prevAsc) := by
      refine prod_RA_le_mulOpensProd hN5 hdesc t (e :: prevAsc) St heq'
        (fun a ha b hb hab => hinj (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1 hab)
        (fun q hq => hq2 q (Finset.mem_filter.mp hq).1)
        (fun q hq => ?_)
      obtain ⟨hqS, hne⟩ := Finset.mem_filter.mp hq
      obtain ⟨e', he', hge', hbd⟩ := hS q hqS
      rcases List.mem_cons.mp he' with rfl | het
      · exact absurd hge' hne
      · exact ⟨e', het, hge', hbd⟩
    have hSe : ∏ q ∈ Se, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ (((mc : ℕ) : ℚ) + 1) / (((mc : ℕ) : ℚ) - 1) := by
      by_cases hne : Se.Nonempty
      · obtain ⟨q0, hq0⟩ := hne
        have hsing : Se = {q0} := by
          ext q; rw [Finset.mem_singleton]
          constructor
          · intro hq
            have h1 := (Finset.mem_filter.mp hq).2
            have h2 := (Finset.mem_filter.mp hq0).2
            exact hinj (Finset.mem_filter.mp hq).1 (Finset.mem_filter.mp hq0).1 (h1.trans h2.symm)
          · rintro rfl; exact hq0
        rw [hsing, Finset.prod_singleton]
        obtain ⟨hq0S, hge0⟩ := Finset.mem_filter.mp hq0
        obtain ⟨e', he', hge', hbd⟩ := hS q0 hq0S
        rcases List.mem_cons.mp he' with rfl | het
        · exact B_anti (by omega) (hbd prevAsc h_asc h_sub h_all)
        · exact absurd (hge'.symm.trans hge0) (hno_dup e' het)
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.prod_empty]; exact hf1
    have hSt0 : (0 : ℚ) ≤ ∏ q ∈ St, (((q : ℚ) + 1) / ((q : ℚ) - 1)) :=
      Finset.prod_nonneg fun q hq => B_nonneg (by have := hq2 q (Finset.mem_filter.mp hq).1; omega)
    rw [← hsplit]
    exact mul_le_mul hSe hSt hSt0 (le_trans zero_le_one hf1)

theorem balance_q {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    (1 + 1 / (2 : ℚ) ^ m) * (2188 / 2187) * ∏ p ∈ P, (1 + 1 / (p : ℚ)) = 2 := by
  have hpos : ∀ p ∈ P, 0 < p := fun p hp => (C.hP p hp).1.pos
  have hY : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) := Finset.prod_pos fun p hp => by exact_mod_cast hpos p hp
  have hcast : ((2 : ℚ) ^ m + 1) * 2188 * ∏ p ∈ P, ((p : ℚ) + 1) = 2 ^ (m + 1) * 2187 * ∏ p ∈ P, (p : ℚ) := by
    have h := congrArg (Nat.cast : ℕ → ℚ) C.E
    push_cast at h; exact h
  have e : ∏ p ∈ P, (1 + 1 / (p : ℚ)) = (∏ p ∈ P, ((p : ℚ) + 1)) / ∏ p ∈ P, (p : ℚ) := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have : (0 : ℚ) < p := by exact_mod_cast hpos p hp
    field_simp
  have h2 : (0 : ℚ) < (2 : ℚ) ^ m := by positivity
  rw [e]; field_simp; rw [pow_succ] at hcast; linarith

theorem weight_list : ∀ X : List ℕ, (∀ x ∈ X, 0 < x) →
    (X.map (fun x : ℕ => 1 + 1 / (x : ℚ))).prod = (succProd X : ℚ) / (X.prod : ℚ)
  | [], _ => by simp [succProd]
  | x :: t, h => by
    have hx : (0 : ℚ) < x := by exact_mod_cast h x List.mem_cons_self
    have ht : (0 : ℚ) < (t.prod : ℚ) := by exact_mod_cast List.prod_pos (fun a ha => h a (List.mem_cons_of_mem _ ha))
    have ih := weight_list t (fun a ha => h a (List.mem_cons_of_mem _ ha))
    unfold succProd at ih ⊢
    rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.prod_cons, List.prod_cons]
    push_cast; field_simp

set_option maxHeartbeats 1200000 in
theorem low_kill {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X F : List ℕ}
    {OQ : List (ℕ × ℕ)} {S Pi N PN k mode : ℕ}
    (b : Base P X F OQ S Pi) (hcl : ∀ p ∈ P, p < N → p ∈ X)
    (hPN : PN = 2 ^ k) (hPN1 : PN ≤ N) (hPN2 : N < 2 * PN)
    (hchk : lowOkMode mode F OQ S Pi N PN = true) : False := by
  classical
  unfold lowOkMode at hchk; dsimp only at hchk
  cases hN5b : Nat.blt N 5
  · rw [hN5b, cond_false] at hchk
    have hN5 : 5 ≤ N := blt_false.mp hN5b
    set kadv := cond (Nat.beq mode 0) 1 (cond (Nat.beq mode 1) 2 (cond (Nat.beq mode 2) 4 6))
    obtain ⟨g, hg⟩ := exists_child ({3} : Finset ℕ)
    have hnz : ∀ {c : ℕ}, c ∉ ({3} : Finset ℕ) → c ≠ 3 := fun h h' => h (Finset.mem_singleton.mpr h')
    have hQP : ∀ q ∈ P.filter (fun p => p ∉ X), q ∈ P := fun q hq => (Finset.mem_filter.mp hq).1
    have hQX : ∀ q ∈ P.filter (fun p => p ∉ X), q ∉ X := fun q hq => (Finset.mem_filter.mp hq).2
    have hQN : ∀ q ∈ P.filter (fun p => p ∉ X), N ≤ q := fun q hq => by
      by_contra hlt; exact hQX q hq (hcl q (hQP q hq) (by omega))
    have hgp : ∀ p ∈ P, g p ≠ 1 → (g p).Prime ∧ g p ≠ 2 ∧ g p ≠ 3 ∧ g p ∈ P ∧ 2 * g p ≤ p + 1 :=
      fun p hp h1 => by
        obtain ⟨hc, hc2, hcN⟩ := (hg p).2.2.1 h1
        exact ⟨hc, hc2, hnz hcN, C.s1 _ hc hc2 (hnz hcN) p hp (hg p).1,
          two_mul_le hc hc2 (C.hP p hp).1 (C.hP p hp).2 (hg p).1⟩
    have hg1 : ∀ q ∈ P.filter (fun p => p ∉ X), g q ∈ P.filter (fun p => p ∉ X) → g q ≠ 1 :=
      fun q _ hgq h1 => by
        have := (C.hP _ (hQP _ hgq)).1; rw [h1] at this; exact Nat.not_prime_one this
    have hpath := path_bound g (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1)) (P.filter (fun p => p ∉ X)).card
      (P.filter (fun p => p ∉ X)) rfl
      (fun q hq => (C.hP q (hQP q hq)).1.pos)
      (fun q hq hgq => by obtain ⟨hc, -, -, -, h2⟩ := hgp q (hQP q hq) (hg1 q hq hgq); have := hc.two_le; omega)
      (fun q hq q' hq' hgq he => by
        obtain ⟨hc, hc2, hcz, -, -⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
        exact C.s3 _ hc hc2 hcz q (hQP q hq) q' (hQP q' hq') (hg q).1 (he ▸ (hg q').1))
      (fun q hq => one_add_le_B (C.hP q (hQP q hq)).1.two_le)
      (fun q hq hgq => by
        obtain ⟨hc, -, -, -, h2⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
        exact B_step hc.two_le h2)
    generalize hRdef : (P.filter (fun p => p ∉ X)).filter (fun q => g q ∉ P.filter (fun p => p ∉ X)) = R at hpath
    have hRQ : ∀ q ∈ R, q ∈ P.filter (fun p => p ∉ X) := fun q hq => by
      rw [← hRdef] at hq; exact (Finset.mem_filter.mp hq).1
    have hRg : ∀ q ∈ R, g q ∉ P.filter (fun p => p ∉ X) := fun q hq => by
      rw [← hRdef] at hq; exact (Finset.mem_filter.mp hq).2
    have hRP : ∀ q ∈ R, q ∈ P := fun q hq => hQP q (hRQ q hq)
    have hβ0 : ∀ q ∈ R, (0 : ℚ) ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) := fun q hq =>
      B_nonneg (C.hP q (hRP q hq)).1.pos
    set RA := R.filter (fun q => g q ≠ 1)
    set R1 := R.filter (fun q => ¬ g q ≠ 1)
    set RB := R1.filter (fun q => 3 ∣ q + 1)
    set RC := R1.filter (fun q => ¬ 3 ∣ q + 1)
    have hinjA : Set.InjOn g (RA : Set ℕ) := fun q hq q' hq' he => by
      obtain ⟨hqR, h1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
      obtain ⟨hqR', -⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq')
      obtain ⟨hc, hc2, hcz, -, -⟩ := hgp q (hRP q hqR) h1
      exact C.s3 _ hc hc2 hcz q (hRP q hqR) q' (hRP q' hqR') (hg q).1 (he ▸ (hg q').1)
    have hprodA : ∏ q ∈ RA, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
        mulOpensProd N PN (ledgerLeftA S) kadv F OQ [] := by
      refine prod_RA_le_mulOpensProd hN5 b.oq_desc OQ [] RA rfl hinjA
        (fun q hq => (C.hP q (hRP q (Finset.mem_filter.mp hq).1)).1.two_le) fun q hq => ?_
      obtain ⟨hqR, h1⟩ := Finset.mem_filter.mp hq
      have hqP := hRP q hqR
      obtain ⟨hc, hc2, hcz, hcP, -⟩ := hgp q hqP h1
      have hcX : g q ∈ X := by
        by_contra hcX; exact hRg q hqR (Finset.mem_filter.mpr ⟨hcP, hcX⟩)
      have hop : g q ∈ opens X := mem_opens_iff.mpr ⟨hcX,
        isClosed_false.mpr ⟨fun e => C.hc547 q hqP (e ▸ (hg q).1), fun e => C.hc257 q hqP (e ▸ (hg q).1)⟩,
        fun x hx hcx => hQX q (hRQ q hqR) ((C.s3 _ hc hc2 hcz q hqP x (b.xP x hx) (hg q).1 hcx) ▸ hx)⟩
      obtain ⟨e, he, hec⟩ := b.op _ hop
      refine ⟨e, he, hec.symm, fun gt hasc hsub hall => ?_⟩
      exact minChildRoot_le C b hcl hPN hPN1 hPN2 he hasc hsub hall hqP (hQX q (hRQ q hqR))
        (hQN q (hRQ q hqR)) (hec.symm ▸ (hg q).1)
        (fun c' hc' hc'2 hc'3 hcd' => hec.symm ▸ (hg q).2.2.2 c' hc' hc'2 (by simpa using hc'3) hcd') kadv
    have hpowC : ∀ q ∈ RC, q.Prime ∧ N ≤ q ∧ ∃ k', q + 1 = 2 ^ k' := fun q hq => by
      obtain ⟨hq1, hzq⟩ := Finset.mem_filter.mp hq
      obtain ⟨hqR, hg1'⟩ := Finset.mem_filter.mp hq1
      refine ⟨(C.hP q (hRP q hqR)).1, hQN q (hRQ q hqR), two_pow_of_no_odd_prime fun c hc hc2 hcd => ?_⟩
      have := (hg q).2.1 (not_not.mp hg1') c hc hc2 hcd
      rw [Finset.mem_singleton] at this
      exact hzq (this ▸ hcd)
    obtain ⟨hmt_pos, hprodC⟩ := mersenneTail_spec hN5 hpowC
    have hcardB : RB.card ≤ ledgerLeftA S := by
      refine ledger_spec fun hd => ?_
      have hsub : ∀ q ∈ RB, q ∈ R := fun q hq => (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
      have h1 := prod_mul_dvd b.xP b.nd (T := RB) (fun q hq => hRP q (hsub q hq))
        (fun q hq => hQX q (hRQ q (hsub q hq)))
      have h2 : 3 ^ RB.card ∣ ∏ q ∈ RB, (q + 1) := by
        rw [← Finset.prod_const]
        exact Finset.prod_dvd_prod_of_dvd _ _ fun q hq => (Finset.mem_filter.mp hq).2
      rw [← b.hS] at h1
      exact C.led (hd.trans ((Nat.mul_dvd_mul_right h2 S).trans h1))
    have hXpos : ∀ x ∈ X, 0 < x := fun x hx => (C.hP x (b.xP x hx)).1.pos
    have hPipos : 0 < Pi := b.hPi ▸ List.prod_pos hXpos
    have hden0 : 0 < Nat.mul (Nat.mul BASE_DEN Pi) (mersenneTail N).2 :=
      Nat.mul_pos (Nat.mul_pos (by unfold BASE_DEN; norm_num) hPipos) hmt_pos
    have hbase_rat : (BASE_NUM : ℚ) / (BASE_DEN : ℚ) = (1 + 1 / (2 : ℚ) ^ 64) * (2188 / 2187) / 2 := by
      unfold BASE_NUM BASE_DEN; norm_num
    have hlt_mul := mulOpens_lt_one N PN (ledgerLeftA S) kadv F hN5 OQ []
      (Nat.mul (Nat.mul BASE_NUM S) (mersenneTail N).1)
      (Nat.mul (Nat.mul BASE_DEN Pi) (mersenneTail N).2) hden0 hchk
    have hnum_rat : ((Nat.mul (Nat.mul BASE_NUM S) (mersenneTail N).1 : ℕ) : ℚ) /
        ((Nat.mul (Nat.mul BASE_DEN Pi) (mersenneTail N).2 : ℕ) : ℚ) =
        ((1 + 1 / (2 : ℚ) ^ 64) * (2188 / 2187) / 2) * ((S : ℚ) / (Pi : ℚ)) *
          (((mersenneTail N).1 : ℚ) / ((mersenneTail N).2 : ℚ)) := by
      have hPiQ : (0 : ℚ) < Pi := by exact_mod_cast hPipos
      have hmtQ : (0 : ℚ) < (mersenneTail N).2 := by exact_mod_cast hmt_pos
      have hBDQ : (0 : ℚ) < BASE_DEN := by unfold BASE_DEN; norm_num
      change ((BASE_NUM * S * (mersenneTail N).1 : ℕ) : ℚ) /
        ((BASE_DEN * Pi * (mersenneTail N).2 : ℕ) : ℚ) = _
      rw [← hbase_rat]; push_cast; field_simp
    rw [hnum_rat] at hlt_mul
    have hprodB : ∏ q ∈ RB, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
        if ledgerLeftA S = 0 then 1
        else (((minP23 N PN (ledgerLeftA S) kadv F : ℕ) : ℚ) + 1) ^ ledgerLeftA S /
          (((minP23 N PN (ledgerLeftA S) kadv F : ℕ) : ℚ) - 1) ^ ledgerLeftA S := by
      by_cases hl0 : ledgerLeftA S = 0
      · rw [if_pos hl0]
        have hRB0 : RB = ∅ := Finset.card_eq_zero.mp (by omega)
        rw [hRB0, Finset.prod_empty]
      · rw [if_neg hl0]
        set q0 := minP23 N PN (ledgerLeftA S) kadv F
        have hq0_5 : 5 ≤ q0 := le_trans hN5 (minP23_ge_N N PN (ledgerLeftA S) kadv F)
        have hq0Q : (5 : ℚ) ≤ q0 := by exact_mod_cast hq0_5
        have hB_q0_1 : (1 : ℚ) ≤ ((q0 : ℚ) + 1) / ((q0 : ℚ) - 1) := by
          rw [le_div_iff₀ (by linarith)]; linarith
        have hle_each : ∀ q ∈ RB, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ ((q0 : ℚ) + 1) / ((q0 : ℚ) - 1) := by
          intro q hq
          obtain ⟨hq1, hq3⟩ := Finset.mem_filter.mp hq
          obtain ⟨hqR, hg1'⟩ := Finset.mem_filter.mp hq1
          have hqp := (C.hP q (hRP q hqR)).1
          have hq2 := (C.hP q (hRP q hqR)).2
          have hqF : q ∉ F := fun hm => hQX q (hRQ q hqR) (b.fX q hm)
          have hqodd : q % 2 = 1 := by rcases hqp.eq_two_or_odd with h | h; exact absurd h hq2; exact h
          obtain ⟨i, u, hu, hiu⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := q + 1) (by omega) 2 (by norm_num)
          have hu0 : u ≠ 0 := by rintro rfl; rw [mul_zero] at hiu; omega
          obtain ⟨j, d, hd, hjd⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := u) hu0 3 (by norm_num)
          have hd1 : d = 1 := by
            by_contra hdne
            obtain ⟨c, hc, hcd⟩ := Nat.exists_prime_and_dvd hdne
            have hc2 : c ≠ 2 := fun h2 => hu (by rw [hjd]; exact (h2 ▸ hcd).mul_left _)
            have hc3 : c ≠ 3 := fun h3 => hd (h3 ▸ hcd)
            have hcq : c ∣ q + 1 := ⟨2 ^ i * 3 ^ j * (d / c), by
              rw [hiu, hjd]; have := Nat.mul_div_cancel' hcd
              calc 2 ^ i * (3 ^ j * d) = 2 ^ i * 3 ^ j * (c * (d / c)) := by rw [this]; ring
                _ = c * (2 ^ i * 3 ^ j * (d / c)) := by ring⟩
            have := (hg q).2.1 (not_not.mp hg1') c hc hc2 hcq
            rw [Finset.mem_singleton] at this
            exact hc3 this
          rw [hd1, mul_one] at hjd
          have hqpow : q + 1 = 2 ^ i * 3 ^ j := by rw [hiu, hjd]
          have hi1 : 1 ≤ i := by
            by_contra hi; have hi0 : i = 0 := by omega
            rw [hi0, pow_zero, one_mul] at hiu; exact hu ⟨(q + 1) / 2, by omega⟩
          have hj1 : 1 ≤ j := by
            by_contra hj; have hj0 : j = 0 := by omega
            rw [hj0, pow_zero, mul_one] at hqpow
            have h32 : 3 ∣ 2 ^ i := hqpow ▸ hq3
            have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three Nat.prime_two).mp
              (Nat.prime_three.dvd_of_dvd_pow h32)
            omega
          have hjle : j ≤ ledgerLeftA S := by
            refine ledger_spec fun h8 => ?_
            have hjdvd : 3 ^ j ∣ q + 1 := ⟨2 ^ i, by rw [hqpow]; ring⟩
            have h4 := prod_mul_dvd b.xP b.nd (T := {q}) (Finset.singleton_subset_iff.mpr (hRP q hqR))
              (fun p hp => (Finset.mem_singleton.mp hp) ▸ (hQX q (hRQ q hqR)))
            rw [Finset.prod_singleton, ← b.hS] at h4
            exact C.led (h8.trans ((Nat.mul_dvd_mul_right hjdvd S).trans h4))
          exact B_anti (by omega) (minP23_le hPN hPN1 hPN2 hqp (hQN q (hRQ q hqR)) hqF hi1 hj1 hjle hqpow)
        have h1 : ∏ q ∈ RB, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
            (((q0 : ℚ) + 1) / ((q0 : ℚ) - 1)) ^ RB.card := by
          rw [← Finset.prod_const]
          exact Finset.prod_le_prod (fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1) hle_each
        exact h1.trans (by rw [← div_pow]; exact pow_le_pow_right₀ hB_q0_1 hcardB)
    have hsplit1 := Finset.prod_filter_mul_prod_filter_not R (fun q => g q ≠ 1)
      (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1))
    have hsplit2 := Finset.prod_filter_mul_prod_filter_not R1 (fun q => 3 ∣ q + 1)
      (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1))
    have hA0 : (0 : ℚ) ≤ mulOpensProd N PN (ledgerLeftA S) kadv F OQ [] :=
      le_trans zero_le_one (mulOpensProd_pos N PN (ledgerLeftA S) kadv F hN5 OQ [])
    have hB_prod0 : (0 : ℚ) ≤ ∏ q ∈ RB, (((q : ℚ) + 1) / ((q : ℚ) - 1)) :=
      Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
    have hC_prod0 : (0 : ℚ) ≤ ∏ q ∈ RC, (((q : ℚ) + 1) / ((q : ℚ) - 1)) :=
      Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
    have hRbound : ∏ q ∈ R, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
        (((mersenneTail N).1 : ℚ) / ((mersenneTail N).2 : ℚ)) *
          mulOpensProd N PN (ledgerLeftA S) kadv F OQ [] *
          (if ledgerLeftA S = 0 then 1
           else (((minP23 N PN (ledgerLeftA S) kadv F : ℕ) : ℚ) + 1) ^ ledgerLeftA S /
             (((minP23 N PN (ledgerLeftA S) kadv F : ℕ) : ℚ) - 1) ^ ledgerLeftA S) := by
      have hBC : ∏ q ∈ R1, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
          (if ledgerLeftA S = 0 then 1
           else (((minP23 N PN (ledgerLeftA S) kadv F : ℕ) : ℚ) + 1) ^ ledgerLeftA S /
             (((minP23 N PN (ledgerLeftA S) kadv F : ℕ) : ℚ) - 1) ^ ledgerLeftA S) *
            (((mersenneTail N).1 : ℚ) / ((mersenneTail N).2 : ℚ)) := by
        rw [← hsplit2]
        exact mul_le_mul hprodB hprodC hC_prod0 (le_trans hB_prod0 hprodB)
      have h1 : ∏ q ∈ R, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
          mulOpensProd N PN (ledgerLeftA S) kadv F OQ [] *
            ((if ledgerLeftA S = 0 then 1
              else (((minP23 N PN (ledgerLeftA S) kadv F : ℕ) : ℚ) + 1) ^ ledgerLeftA S /
                (((minP23 N PN (ledgerLeftA S) kadv F : ℕ) : ℚ) - 1) ^ ledgerLeftA S) *
              (((mersenneTail N).1 : ℚ) / ((mersenneTail N).2 : ℚ))) := by
        rw [← hsplit1]
        exact mul_le_mul hprodA hBC (Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp hq).1) hA0
      linarith
    have hfil : P.filter (fun p => p ∈ X) = X.toFinset := by
      ext x; rw [Finset.mem_filter, List.mem_toFinset]; exact ⟨fun h => h.2, fun h => ⟨b.xP x h, h⟩⟩
    have hsplitP := Finset.prod_filter_mul_prod_filter_not P (fun p => p ∈ X) (fun p => 1 + 1 / (p : ℚ))
    rw [hfil, List.prod_toFinset _ b.nd, weight_list X hXpos, ← b.hS, ← b.hPi] at hsplitP
    have hbal := balance_q C
    rw [← hsplitP] at hbal
    have hm64 : (1 : ℚ) / 2 ^ m ≤ 1 / 2 ^ 64 :=
      one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) C.hm)
    have hSq : (0 : ℚ) ≤ (S : ℚ) / (Pi : ℚ) := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have hQle := hpath.trans hRbound
    have hQ0 : (0 : ℚ) ≤ ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)) :=
      Finset.prod_nonneg fun p _ => by positivity
    have h1 : (1 + 1 / (2 : ℚ) ^ m) * (2188 / 2187) ≤ (1 + 1 / (2 : ℚ) ^ 64) * (2188 / 2187) :=
      mul_le_mul_of_nonneg_right (by linarith) (by norm_num)
    have h2 : (S : ℚ) / (Pi : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)) ≤
        (S : ℚ) / (Pi : ℚ) * ((((mersenneTail N).1 : ℚ) / ((mersenneTail N).2 : ℚ)) *
          mulOpensProd N PN (ledgerLeftA S) kadv F OQ [] *
          (if ledgerLeftA S = 0 then 1
           else (((minP23 N PN (ledgerLeftA S) kadv F : ℕ) : ℚ) + 1) ^ ledgerLeftA S /
             (((minP23 N PN (ledgerLeftA S) kadv F : ℕ) : ℚ) - 1) ^ ledgerLeftA S)) :=
      mul_le_mul_of_nonneg_left hQle hSq
    have hchain := mul_le_mul h1 h2 (mul_nonneg hSq hQ0) (by positivity)
    linarith
  · rw [hN5b, cond_true] at hchk; exact absurd hchk (by simp)

-- Section 7. Search soundness.

theorem win_of_inv {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X F : List ℕ} {N : ℕ}
    {OQ : List (ℕ × ℕ)} {S Pi : ℕ} (i : Inv P X N F OQ S Pi) (hNlt : N < 2 ^ 64) :
    Win P X N (pow2Le N) (2 * N - 1) F OQ S Pi (genZ N F OQ S 8 1 (2 * pow2Le N) []) := by
  have hgp := genZ_props N F OQ S 8 1 (2 * pow2Le N) [] List.Pairwise.nil (fun _ h => absurd h List.not_mem_nil)
  have hple := pow2Le_le i.hN
  have hplt := pow2Le_lt (lt_trans hNlt (by norm_num : 2 ^ 64 < 2 ^ 128))
  refine ⟨i.base, i.hN, by omega, pow2Le_pow2 N, fun v hv => ?_, i.oq_lt,
    fun p hp hpW => ?_, i.fge, fun v hv hvX => ?_,
    fun v hv => ⟨(hgp.2 v hv).1, (hgp.2 v hv).2.1⟩, hgp.1⟩
  · have hvb := hgp.2 v hv
    exact ⟨le_trans hple hvb.1, by omega⟩
  · by_cases hpN : p < N
    · exact Or.inl (i.cl p hp hpN)
    · by_cases hpX : p ∈ X
      · exact Or.inl hpX
      · exact Or.inr (cand_mem C i hNlt hp hpN hpW hpX)
  · have hd := (hgp.2 v hv).2.2
    have hvF : v ∈ F := i.fge v hvX (hgp.2 v hv).1
    unfold dead at hd
    rw [(memB_iff v F).mpr hvF, Bool.true_or, Bool.or_true] at hd
    exact absurd hd (by simp)

theorem win_cl_head {P : Finset ℕ} {X F : List ℕ} {N PN W y : ℕ} {OQ : List (ℕ × ℕ)}
    {S Pi : ℕ} {r : List ℕ} (w : Win P X N PN W F OQ S Pi (y :: r)) :
    ∀ p ∈ P, p < y → p ∈ X := by
  intro p hp hpy
  have hyW : y < W := (w.lb y List.mem_cons_self).2
  rcases w.cov p hp (lt_trans hpy hyW) with h | h
  · exact h
  · rcases List.mem_cons.mp h with rfl | hr
    · omega
    · have := (List.pairwise_cons.mp w.lsort).1 p hr
      omega

theorem pny_spec {PN y k : ℕ} (hPN : PN = 2 ^ k) (h1 : PN ≤ y) (h2 : y < 4 * PN) :
    ∃ k', cond (Nat.ble (Nat.mul 2 PN) y) (Nat.mul 2 PN) PN = 2 ^ k' ∧
      cond (Nat.ble (Nat.mul 2 PN) y) (Nat.mul 2 PN) PN ≤ y ∧
      y < 2 * cond (Nat.ble (Nat.mul 2 PN) y) (Nat.mul 2 PN) PN := by
  cases hb : Nat.ble (Nat.mul 2 PN) y
  · rw [cond_false]
    exact ⟨k, hPN, h1, ble_false.mp hb⟩
  · rw [cond_true]
    exact ⟨k + 1, by change 2 * PN = 2 ^ (k + 1); rw [hPN, pow_succ]; ring,
      Nat.le_of_ble_eq_true hb, by change y < 2 * (2 * PN); omega⟩

theorem inv_incl {P : Finset ℕ} {X F : List ℕ} {N PN W y : ℕ}
    {OQ : List (ℕ × ℕ)} {S Pi : ℕ} {r : List ℕ}
    (w : Win P X N PN W F OQ S Pi (y :: r)) (hyP : y ∈ P) :
    Inv P (y :: X) (y + 1) (keepGe (y + 1) F) (consO y PN (keepO (y + 1) OQ)) ((y + 1) * S) (y * Pi) := by
  have b := w.base
  have hyX : y ∉ X := w.lnotX y List.mem_cons_self
  have hyN : N ≤ y := (w.lb y List.mem_cons_self).1
  have hcl_y := win_cl_head w
  obtain ⟨kPN, hkPN⟩ := w.hPN
  have hyPN := w.hPN_l y List.mem_cons_self
  have hXP' : ∀ x ∈ y :: X, x ∈ P := fun x hx => (List.mem_cons.mp hx).elim (fun e => e ▸ hyP) (b.xP x)
  have hnd' : (y :: X).Nodup := List.nodup_cons.mpr ⟨hyX, b.nd⟩
  have hS' : (y + 1) * S = succProd (y :: X) := by rw [succProd_cons, b.hS]
  have hPi' : y * Pi = (y :: X).prod := by rw [List.prod_cons, b.hPi]
  have hdesc_k : (keepO (y + 1) OQ).Pairwise (fun a c => c.1 < a.1) :=
    b.oq_desc.sublist (keepO_sublist (y + 1) OQ)
  refine ⟨⟨hXP', hnd', hS', hPi', fun e he => ?_, ?_, fun c hc => ?_,
    fun x hx => List.mem_cons_of_mem _ (b.fX x ((mem_keepGe _ F x).mp hx).1)⟩,
    by omega, fun e he => ?_, fun p hp hpy => ?_, fun x hx hxy => ?_⟩
  · unfold consO at he
    cases hcl : isClosed y
    · rw [hcl, cond_false] at he
      rcases List.mem_cons.mp he with rfl | he
      · refine ⟨List.mem_cons_self, ?_⟩
        dsimp only
        exact pny_spec hkPN hyPN.1 hyPN.2
      · have h1 := ((mem_keepO _ OQ e).mp he).1
        exact ⟨List.mem_cons_of_mem _ (b.oq e h1).1, (b.oq e h1).2⟩
    · rw [hcl, cond_true] at he
      have h1 := ((mem_keepO _ OQ e).mp he).1
      exact ⟨List.mem_cons_of_mem _ (b.oq e h1).1, (b.oq e h1).2⟩
  · unfold consO
    cases isClosed y
    · rw [cond_false]
      refine List.pairwise_cons.mpr ⟨fun e he => ?_, hdesc_k⟩
      have h1 := ((mem_keepO _ OQ e).mp he).1
      exact lt_of_lt_of_le (w.oq_lt e h1) hyN
    · rw [cond_true]; exact hdesc_k
  · obtain ⟨hcm, hcc, hcd⟩ := mem_opens_iff.mp hc
    unfold consO
    rcases List.mem_cons.mp hcm with rfl | hcX
    · rw [hcc, cond_false]; exact ⟨_, List.mem_cons_self, rfl⟩
    · have hop : c ∈ opens X :=
        mem_opens_iff.mpr ⟨hcX, hcc, fun x hx => hcd x (List.mem_cons_of_mem _ hx)⟩
      obtain ⟨e, he, hec⟩ := b.op c hop
      have hk : e ∈ keepO (y + 1) OQ :=
        (mem_keepO _ OQ e).mpr ⟨he, by rw [hec]; exact hcd y List.mem_cons_self⟩
      cases isClosed y
      · rw [cond_false]; exact ⟨e, List.mem_cons_of_mem _ hk, hec⟩
      · rw [cond_true]; exact ⟨e, hk, hec⟩
  · unfold consO at he
    cases hcl : isClosed y
    · rw [hcl, cond_false] at he
      rcases List.mem_cons.mp he with rfl | he
      · dsimp only; omega
      · have h1 := ((mem_keepO _ OQ e).mp he).1
        have := w.oq_lt e h1; omega
    · rw [hcl, cond_true] at he
      have h1 := ((mem_keepO _ OQ e).mp he).1
      have := w.oq_lt e h1; omega
  · by_cases hpy' : p = y
    · exact hpy' ▸ List.mem_cons_self
    · exact List.mem_cons_of_mem _ (hcl_y p hp (by omega))
  · rcases List.mem_cons.mp hx with rfl | hx
    · omega
    · exact (mem_keepGe _ F x).mpr ⟨w.fge x hx (by omega), hxy⟩

theorem win_excl {P : Finset ℕ} {X F : List ℕ} {N PN W y : ℕ} {OQ : List (ℕ × ℕ)}
    {S Pi : ℕ} {r : List ℕ}
    (w : Win P X N PN W F OQ S Pi (y :: r)) (hyP : y ∉ P) :
    Win P X (y + 1) PN W (keepGe (y + 1) F) OQ S Pi r := by
  have b := w.base
  have hyN : N ≤ y := (w.lb y List.mem_cons_self).1
  have hyW : y < W := (w.lb y List.mem_cons_self).2
  obtain ⟨hylt, hrsort⟩ := List.pairwise_cons.mp w.lsort
  refine ⟨⟨b.xP, b.nd, b.hS, b.hPi, b.oq, b.oq_desc, b.op, fun x hx => b.fX x ((mem_keepGe _ F x).mp hx).1⟩,
    by omega, by omega, w.hPN, fun v hv => w.hPN_l v (List.mem_cons_of_mem _ hv),
    fun e he => by have := w.oq_lt e he; omega,
    fun p hp hpW => ?_,
    fun x hx hxy => (mem_keepGe _ F x).mpr ⟨w.fge x hx (by omega), hxy⟩,
    fun v hv => w.lnotX v (List.mem_cons_of_mem _ hv),
    fun v hv => ⟨by have := hylt v hv; omega, (w.lb v (List.mem_cons_of_mem _ hv)).2⟩, hrsort⟩
  rcases w.cov p hp hpW with h | h
  · exact Or.inl h
  · rcases List.mem_cons.mp h with rfl | hr
    · exact absurd hp hyP
    · exact Or.inr hr

theorem sound {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (holes : List Hole)
    (hh : ∀ Pi N S F OQ, (Pi, N, S, F, OQ) ∈ holes → ∀ X, Inv P X N F OQ S Pi → False) :
    ∀ (f N PN W : ℕ) (F : List ℕ) (OQ : List (ℕ × ℕ)) (S Pi : ℕ) (ol : Option (List ℕ)) (h : ℕ) (X : List ℕ),
      (match ol with | none => Inv P X N F OQ S Pi | some l => Win P X N PN W F OQ S Pi l) →
      (search holes f N PN W F OQ S Pi ol h).isSome = true → False
  | 0, _, _, _, _, _, _, _, _, _, _, _, hs => by simp [search] at hs
  | f + 1, N, PN, W, F, OQ, S, Pi, none, h, X, hi, hs => by
    unfold search at hs; dsimp only at hs
    cases hup : upOkA Pi S
    · rw [hup, cond_false] at hs
      have hi1 := jump_inv C hi hup
      set N1 := maxN N (jumpFloor S Pi)
      set F1 := keepGe N1 F
      cases hhole : isHole holes Pi N1 S F1 OQ
      · rw [hhole, cond_false] at hs
        cases hltb : Nat.blt N1 18446744073709551616
        · rw [hltb, cond_false] at hs; simp at hs
        · rw [hltb, cond_true] at hs
          have hlt : N1 < 2 ^ 64 := lt_of_lt_of_eq (Nat.blt_eq.mp hltb) (by norm_num)
          cases hbit : Nat.beq (Nat.mod h 2) 1
          · rw [hbit, cond_false] at hs
            exact sound C holes hh f N1 (pow2Le N1) (2 * N1 - 1) F1 OQ S Pi (some _) (Nat.div h 2) X (win_of_inv C hi1 hlt) hs
          · rw [hbit, cond_true] at hs
            cases hlow : lowOkMode (Nat.mod (Nat.div h 2) 4) F1 OQ S Pi N1 (pow2Le N1)
            · rw [hlow, cond_false] at hs; simp at hs
            · obtain ⟨kp, hkp⟩ := pow2Le_pow2 N1
              exact low_kill C hi1.base hi1.cl hkp (pow2Le_le hi1.hN)
                (pow2Le_lt (lt_trans hlt (by norm_num : 2 ^ 64 < 2 ^ 128))) hlow
      · exact hh _ _ _ _ _ (isHole_mem holes _ _ _ _ _ hhole) X hi1
    · exact up_kill C hi.base hup
  | f + 1, N, PN, W, F, OQ, S, Pi, some [], h, X, hw, hs => by
    unfold search at hs
    have hi : Inv P X W (keepGe W F) OQ S Pi :=
      ⟨⟨hw.base.xP, hw.base.nd, hw.base.hS, hw.base.hPi, hw.base.oq, hw.base.oq_desc, hw.base.op,
        fun x hx => hw.base.fX x ((mem_keepGe W F x).mp hx).1⟩,
       le_trans hw.hN hw.hNW, fun e he => lt_of_lt_of_le (hw.oq_lt e he) hw.hNW,
       fun p hp hpW => (hw.cov p hp hpW).resolve_right List.not_mem_nil,
       fun x hx hxW => (mem_keepGe W F x).mpr ⟨hw.fge x hx (le_trans hw.hNW hxW), hxW⟩⟩
    exact sound C holes hh f W 1 W (keepGe W F) OQ S Pi none h X hi hs
  | f + 1, N, PN, W, F, OQ, S, Pi, some (y :: r), h, X, hw, hs => by
    unfold search at hs; dsimp only at hs
    cases hbit : Nat.beq (Nat.mod h 2) 1
    · rw [hbit, cond_false] at hs
      cases hleft : search holes f (Nat.succ y) 1 (Nat.succ y) (keepGe (Nat.succ y) F)
          (consO y PN (keepO (Nat.succ y) OQ)) (Nat.mul (Nat.succ y) S) (Nat.mul y Pi) none (Nat.div h 2) with
      | none => rw [hleft] at hs; simp at hs
      | some h2 =>
        rw [hleft] at hs
        by_cases hyP : y ∈ P
        · exact sound C holes hh f (Nat.succ y) 1 (Nat.succ y) (keepGe (Nat.succ y) F)
            (consO y PN (keepO (Nat.succ y) OQ)) (Nat.mul (Nat.succ y) S) (Nat.mul y Pi) none (Nat.div h 2) (y :: X)
            (inv_incl hw hyP) (by rw [hleft]; rfl)
        · exact sound C holes hh f (y + 1) PN W _ _ _ _ (some r) h2 X (win_excl hw hyP) hs
    · rw [hbit, cond_true] at hs
      cases hlow : lowOkMode (Nat.mod (Nat.div h 2) 4) F OQ S Pi y
          (cond (Nat.ble (Nat.mul 2 PN) y) (Nat.mul 2 PN) PN)
      · rw [hlow, cond_false] at hs; simp at hs
      · obtain ⟨kPN, hkPN⟩ := hw.hPN
        have hyPN := hw.hPN_l y List.mem_cons_self
        obtain ⟨k', hk', hk1, hk2⟩ := pny_spec hkPN hyPN.1 hyPN.2
        exact low_kill C hw.base (win_cl_head hw) hk' hk1 hk2 hlow

theorem chunk_sound {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (holes : List Hole)
    (hh : ∀ Pi N S F OQ, (Pi, N, S, F, OQ) ∈ holes → ∀ X, Inv P X N F OQ S Pi → False)
    (f N : ℕ) (F : List ℕ) (OQ : List (ℕ × ℕ)) (S Pi h : ℕ)
    (hs : (search holes f N 1 N F OQ S Pi none h).isSome = true) :
    ∀ X, Inv P X N F OQ S Pi → False :=
  fun X i => sound C holes hh f N 1 N F OQ S Pi none h X i hs

theorem inv_root {P : Finset ℕ} {X : List ℕ}
    (hXP : ∀ x ∈ X, x ∈ P) (hn : X.Nodup) (hop : opens X = [])
    (hcl : ∀ p ∈ P, p < 3 → p ∈ X) :
    Inv P X 3 X [] (succProd X) X.prod :=
  ⟨⟨hXP, hn, rfl, rfl, fun _ h => absurd h List.not_mem_nil, List.Pairwise.nil,
    fun c hc => absurd (hop ▸ hc) List.not_mem_nil, fun _ hx => hx⟩,
   by norm_num, fun _ h => absurd h List.not_mem_nil, hcl, fun _ hx _ => hx⟩

-- Section 8. The search chunks.

def xRoot : List ℕ := [11, 23, 43, 137, 257, 547]
def x47 : List ℕ := xRoot
def q47 : List (ℕ × ℕ) := []
def h47 : ℕ := 0x124240480
def x46 : List ℕ := [7, 5] ++ x47
def q46 : List (ℕ × ℕ) := [(7, 4), (5, 4)]
def h46 : ℕ := 0x92209201212209209058245882c4ab004b05992c000049229340cd15f6580013429a6803a5aa1665b002d81b41dd56c0eabb400074dd0e8d3e02b340ae87af815dbc00003a756d34cb06e8002c6680d2da00000add006e837406e9d3a7c0074b68345af4016da0aeaf0b4b782f0003a6d80756ba1d50b6ba0143740003ab78740ad9d02d747400000575f006cd534003ed500029241d0d5740036bc5e756d0281d57401ebe1a0e8ea9796ba80754b56d02daa0754e3a0002c01614594036e80960dd5745a6815d0a005a68000696af801dd0a006e80957401a0b06c34dd34001d2d740a000684d000f4da0168aeba140503a25802ce9d374001e8074755d3a1d3baaede003b5d5740015d0006c3e77dd007eda0381baa5b05a74a002f8161d1d2874005a05a680f803a53400755da016f15db40b6d0002bb680b795d02d3a70e9ed3abc00e9dc002de002def6be2f3ef6da74b400bf80000000001b5a0e8e80d9858d9d003e24817c0b359a0069dd51400be0eaa8000d9d17c5af837c5756de00000e80ef0755d0ae82d1d6f0ebd0380169783e5e280aeade1a5b6803a740e8e8000bd4ae81d0052cdd0e9d500b5f0574750058cd06aba001a34b5f002da01d75b6b74000016517832c575dd19a0f9d002f3a0003ae9ba005e029a0a001ba2d5b59a00361a002d163a17da001d281f6ef8053ef803aa755d3a15d0003ba50e8bce80363a51694e9b7c0069d02be516ad000dd0740b47ce83d02d2d01683a02d1d00001a3b42974507cd5740075d00a6868dd12e800acb050000b58b36580075d0df001dbc014ab60b286e803eb4e9b1b1d0b7803657403a5eb415d000b7877428005e0000004891b04d9224900058024b0d9600048b0121634159a00920923039223048cdb0c6edbadda00003e0a5b00dd5a05af6875783f5e0e0000016c199224145258012243224121120049180b1609090e94166c8149b315d0002cd91474002cedd00694b1f00cd16ba00f8f8dd53a740074da8595e82f1d39d15e968001b3aba00340380024241213121305121126191894cd02966198cd95d006e815d0c9a01ba2fadd0005ad85a8e81d56e8eabe000005360754a74365a17fa0768168000000ba001222170b12c068160d36dd00000b0d3e0c8cd005d00e869f00d05a74758574d415be002d81741d740000cb32c8006bd2e80075b30c293a67543a00e99d53a6680740ae86756d057c0eadbc01f37400755d3df7f0e9d15d017968edd00eadaa07545bc2f002f2d516a8000000ea9d5741eda00eadbc001d3a1d0e96ba01df3fa02f296d1eda2f00ae85e74a680a3be1f500006c1f0006c668adf015d0065d01a15d074668741ed0b682f15d1a05ae016f1578e8000af80cb000e8cd00e8002e85755d007ceaa803a680ee5a57682db40b56be001c5aea815d3874000b5d1429d154e9579fd6e8000280b780000160960b164d002ce0059ccb574001ba1400
def x45 : List ℕ := [127, 61, 47, 31, 19, 13] ++ x46
def q45 : List (ℕ × ℕ) := [(127, 64), (61, 32), (47, 32), (19, 16), (13, 8)]
def h45 : ℕ := 0xc914b503193662d123a19a002e802cdba0a69d02d32c7e4974036e9f3aeef000000dd1c0015ba03742db6deb78a5d05ee8f805b6ba07c3a0000002b755d005a2d82b6740000058e852e81d7c33c3dae85f5ba0000006ab74f8015d3e0ae82f5b436e815d7ae87007c00b5d74007dd7b5d169d2ba016800038ee8b6f016ba002d742f5ef5d0000bd5d0b78b68bce803de2f15d00016d00000bcb49015b1474acd017b7c001d1d3d7c007d6d74005eae8001d5ae802d3a00057c0eba1d566803a3a5a5ae8001d2ba17bba574005efed01eda0b680000074746683ef7807474a000000add0b5ef0015d03a3f4b686e8000015d7401d1d7407436a3f414d5b6ba0000eb6be01ba0e8ead7405b780e96f705a000002ba0d96d0dd007756f01ea8002ba5746e82d74074f85aa280074dd56e80000000dba0ee8d000dd5bc00d39a3ae800c9a01d3a5aed1d7005e5943d57471d2f2d0000ed946e8ae9ed000166365516d1d3a074e800b5d501686e80000a6db402da742da1d16805a742d2da000f9d0b45a3a50e83a02da156a8a1d3f28b40005242c0d8e86e9d0752c6e80e8b1ba1d57c01d2d0e874015f385a0016b7c05a0a01f36f80e80bdd7ce8ea800015d5000074d868680b68346496007c6ba03a3340003e76815ba02d1b1d51d2d0714163a2ba074ed74e8001b1d1b340cd00e8d291f0280e8cb05e0eef806abe03e0015d07deba01e819617bde015d0ead02de2db402805745743aa03aaf80f9f016800a0cd03e05b400534ae800005b41d1a16f0bf80acd9a340502e85adba015f0ead74074ae8f6d05ae81ed0e0000001d29a1d5edd143ee2801960b4756d015d179ba1415da03743a0158001696b169b1b3a076800b6d052dd006e8aa077fda005eae1d03b6f00b5b605ae8015b1ba1c01d1f2daa0e8e8eae8b780f805bc5fd416f01d55b450bcf6dbc001c2ada003ee0000e03da5a02ba0e82fb7f000e9d1eda0bc005e7468aed03b45e02d003e01d1d03a7b5d5ee80000005afb00501db23a605e7429a1d57c00e9f0f6ba7016dbcea80001d5b4000b32b0b4e850d9d06955ba1dd3a5e2f00b4ae81ba60e87dc01d50000575ce8e96d5500a015400b5ba005e3a056596801b60db9a01961d1aa1d005bc3a077c3e17be734a74000001d1a0b69d0000bc6e8755ba02f1f5add0006e8f4ba0dd574001d341edb6de0016be000b6be006e850e94001a003baa68cd28007ad9983db55ef002c7456dd00741ef574016ba16f1a70b541696a802874e9d02b740eade016d0f4745e3d2a8074b781c00017adae87543a74d0015d0ae874000bd55585b401ba00774da8f78ae8b5416ad1680eba80015969aa06a0e8ead5abdd0b0d074b41ba1d5a0140e9df0500015d0ead1401d280037c53c29ae8001db42800ee8aa5632e80758744cb15d056f81d3aa02f015d502db4075d6802dbc50f78af6d6e800755d0b5f000b6d019a0696ba03e3a5b5c0015d0f40361b0e969d3a015d015d075400ef8e007d4d1d2ba2f77c000005674e87403d741d01d6e8002d52d6e801ed60e8074eba00b6b7414028bdd2a87000acccd4eb55ce29a01b2ba93a875c321d774007c2d5a68015da5a028f54b436055eac741d19d07a1d2ba81d15d056e82800b4aa2d17ba0d03a178900eba1c0a000
def x44 : List ℕ := [3061, 1951, 1663, 1531, 1213, 751, 607, 383] ++ x45
def q44 : List (ℕ × ℕ) := [(3061, 2048), (1951, 1024), (1663, 1024), (1213, 1024), (751, 512), (127, 64)]
def h44 : ℕ := 0xadd15d169d178e8aed6006d8e9c0acd0015d5e0b79dd0756d000ae80bd69e800002f15d0754da029bc0e9a037ceaba7c007ae8ae8b5ef0001ef16dbc0281687578b6d74007cf68005e75e05ae80b6d0000014d7400da0dd2d2da28a02bab6801d0016b61d73a3a3a0b6f3a00006eb85a3a0ae8742f1d5bc01ba0b5f016d16af16dbc28b685001d38eaba7b55685e000741d2daaee000002ba16f0178fdeba0281ef7e000ae8bc1fad0ae8755d015d0e9f00003a745740f5d05743742f280756db40074b6d02d740b4b781d3816d5a0001d7b69d5000e96d5a02ba74577802ba700e0001d1a5b402da2d3fae807f5f00005bc2da15d3a1d0016d7428002da1d1d0edb03df78005bc3805743ab6f0017b85eb6816a80ef80f6d17ad2f0017ad7e077c57c1f2ba1d16d16a81405e7474b68140e9795d0e2d002ba1681d2d2d03bab8f68eb78000b56d016da5a00b783d5e17816d2da5ae800016d32d03da179d505741ef142da2d0074aea02d5e0e96d02da1f96f1402f2d03a5a2abb83d57450e8b542f00bcb6d0169ed141697ba0001edbc16d50747472d001d1dd5bc0ae8000bfb80003ae856e815d15d0b682dbcf6ada00e978000001d2ba0757bebc003740dd16d02ba2de2f0e96f016db40002d740b6d02f5000b6f05bcbd403a7e2de05b680000e96969f00bdea87b401b3abe701d2ba0bd6da003a5740bd6ade00e940ae85e740003dbc0e81c0e9d63e00a69d015d1edacd0002ba1c57457c2db400b55d07c0280e8eaba017ade07474b41c19a0aeaba0003ab580f594d0e801f5e1c02c347b6816d05a001f2ba05741d796a800ad9e805343a0016b0f87dc2d3a0e875def01d2f2da141ce96d000e8b45b401795956d0aae8005ae80fc000e9c2fe5ae7fc00ad855743aa1680e9d000001d740e94d03a36682da74b474000a6be016f1a1a5b5d000057434b4000acd943be2de03ab6806d86cea802d5a3f57c5074742f7003a75e0ee83a35ea169eda02da2d50000b4b475b43d05aea8742d01d52a802bab780700f46a8f4dd06802da2d53bdb405ae80502f3a1682d2d53a140003add0000
def x43 : List ℕ := [3061, 1531, 751, 607, 487, 383] ++ x45
def q43 : List (ℕ × ℕ) := [(3061, 2048), (751, 512), (607, 512), (487, 256), (127, 64), (13, 8)]
def h43 : ℕ := 0x1beee805742d7668add001d7bc03aae8169b6c02da0075ba0000ae87b680f40d8ba1be007d6c0375416b074aa280247cd7a87657450e8f4e97db5d000145bc001b2874ca68eff00745e00344e982ba155d0ad87b5d705b6ba000f4756e3e17af3d02f1416db4016f02da39a16da03a005bc02d70015d007569a00b5f01f3f003aae80b682da6c0e87ac52b5aa1d05b40ead0b4ef785eb780005a65ea2ba0696b74003ad2ba3be01eda0bcb5405b400bc74bc02ba05ebd695d2be0b680001d5ebde8007743a005a5a5eb5400168594017d281d503a5bcaa001d5add16de00038ae836eabe0016959ad2a874a1d1d0741d0b4aae8e1d72d15d0bcb4005af800b4e8eba55001da003d7cb6d0001cd1ba01d2d5e70e03a005a02da2b9b600076d5d05b456e81de2b742fbc00001ba2b742baa006e85ae8bc0b56fa002b740b5d402b7457401d2ba0b5695d000b68eaf7a7aa01c0a07cb68500eba03af702f2f7ded00b5d00007c7c5abd6ad00eada0ad8e80add340000eaba0702d005a3abc07aea80f8eb01d3a0015d3a05ae02bae805a12c1fa06e8aeb801d6ae8a06cd15f000ebd62d2ba0f800b5856d816d016af2f005743a003a7c1d000163a74eaba00757af5a000e8f856ae803f01d00ed0a6d5b60af8015ab0ad8655ee77056c32d56470a19a03aa55a55756bae8000e80ea1d02d62d0b54aea97be0574074aa02f3c0d000ee816d0eb4a29a365e05aef816ba053e000b407e5b4e8140e8dd0ae857c2d6e807003a5e0756db5400516be02807b54ecfa8551c77b680ac4b4cc566754b0502da2d768001a3a28a0b58742d52f5740574015d01d0015d0eeade01f0eba0516d5eb6b800aeb803742ab5a1d68002da1d6b606800f696f0f6d316ba001dfee940001ba0e9685b4000bc695b1a2ba2b6c0b4e85a3aae80b6ba0005742ad03a0057474a05743e0dd02da2dae05b40bce000002daed001d5b6f6e801d2da680e800001ae800
def x42 : List ℕ := [8191, 1663, 751, 607, 191] ++ x45
def q42 : List (ℕ × ℕ) := [(8191, 4096), (1663, 1024), (751, 512), (607, 512), (191, 128), (127, 64), (61, 32)]
def h42 : ℕ := 0x1eda00d960a5d006e8574e80aeb874d968ef4003743756ba6000dd57401d575df005edd16d5740017dae8015d0bce9f00179d1d5a000f795d00b5dd3a000745a2800002dd01eeaba000dd2d768000d3ba574ae80007b5da005a00b4f8dab3a01f7ab68af80006d83b4168eb8b4e8755f0074bcbc16daa02f0168e97bdaf6a80b5ed505aa074747416a8b54001ba0b5edbc05bc77bc505bc73d50e95ca000052e82dae9805f5d0c0ae98755b2ba00ef6d503a5b6db6f00016d016da0bc016802f52da2db6d5b680000a1d2ba05b42d03e5eb785e70bc02b600b405968575d00002f2d3d3740b56877c3a7c002ba1d5ae82ba000ae87ebd5d1ef015d1ef05b78141796da02db40001d366c168003a55b45a006e8742d2d341ba1ba01f33400b685a16d01f00b4ae83e07c680178e9d6af2de01f2db403a702d73a0016960016bba700036e83aa6875400ed807c6e80745f43b40ed14000565a17978c16d0e97db402db6a96aa800052ba016a9eb31ad500e75685aa74dd015ad16ad7400056a3a516a96ab8b55d00500b402d1d30576bb5d0e855000295d1a00169d781f32da2db5f00050d95d02ba1681f2f5aa0bc0e801ba0e9eba0001d39d2b2bb41401b3a0e81d5f55d0b4f874f782da005ef4002bb68056e81d0eafa016d154003da7742da16d66800003abc2da0b4f85007ed5a0017daa07568005b474ad474b6815e8002f016af3a1d503d551f80ac6c05968ac9606056596018074d9b036168dd0df00d80d98e9b600695d1680744b568616d015f0add00756f02f55e02ba00bcb4e2d756d0028b4d05b402ba3a03a70017bf1c7400d3d02d3a296d14505ae82fa0f547783a385ab403ae807568dd0e9d0005a2d00e7c05ab432f1781a3ae8b4e9d00025802b624b001d75df058e874689a00000ae85341a7c00b5d02da5a00e9543a7cae800e8e86800015d15d051d1d03a3a074d6a83a75eb6ba000f4ae85e07b4e817ab741680057c0e95f02874aa03a3e0aef9e83aa00ad6a875d00a4569a85ace03a707eb568002b61d0e83aeb5596940eaba0057429d2def80007e2f6e80b4dd07aaa05ab682800f41d19619f334523a3a57400068003aa56cd01d074500
def x41 : List ℕ := [131071, 19423] ++ x42
def q41 : List (ℕ × ℕ) := [(131071, 65536), (19423, 16384), (8191, 4096), (1663, 1024), (751, 512), (191, 128), (127, 64), (61, 32)]
def h41 : ℕ := 0xdb06d81b1b70eb9d57403a3a3a0b6d30074acaef0503a6f6de0dd17d0068ae87ae82f3a75d000f785f47aee855017afa06e8007ae816d516aafa2a817b9dc5e550169a02f3da05e1681f5a140ef8705e74000a159ed03ba7c0ef6ba742805e00742d3a1c74e7000169dd0b6f001d1d0b4d95d01a5ae807ce00574b6805a7c2ba15d1d1ed7400b6805bc2da280b6aba038002f7cff8015f0ae85ee0036742d03aee94ead0ae8b5d00ae857c1f5b79797fbc5aa0007002f7ae85e280eaf05a1c00b4d02ba17d7402f0000aed7c005ae95d003aae80756daf800b6fae800575ba005742af00056f82f55e0bd568a1f52aa85b680000fe978eadaa00bdeba16d0503de0f80e9f0bc1d00a0b5eda00b79c0b56dbc00757da002da28af7b85f5d00b6f1415b0e5b6a82ade02d50000574bca685ae81780005ae81d5b6805aa05b403a7780fb800036f55d0074b4b685bef000e8074a74b5d0016ba0b780adba00b6d0381ba16db400b4b1dd074006e81b2f1d3740000f8ebae8002fb42d57405e74e81d37c0b5402ba14e850001d2ba0757fb6d7740000179b2db450adb1401ba0ead5af78e800074016d6285aacd472d32ad61f0ead602ad3e2fae8001eda16de1ef0f401c000b6853d2d17bdbc2805a0f6af070eeaba002802b6e80756af2f3d7cb405e70016bda0ae96d00005ae800dd0b7be3a001efae829a05b45a3a800e802ba1d16d179f574a003af6beb680000ae8af8ad836b41d0e00bc7477c5bc1d1680b5d002f1600565a7c1d28001b741d3aaf98007ae9874deda695b740007bc2f002815b1d60ae83a2de1d3aae80179d3a2da2d00000a3a51d2aba0cb0b6f0bddd02f7515d074380056e8ae9d574000b5d02f50038ae85b7aba000b785a503a745bc2d3a0002d3a01eda15d05e5ea38ae85abc00003aae9815d0cdf07cb474b6daa0000d05ef5d2df7da00000745ae82da0e979d2da16f03de2da2d502da2d70bc16a8005ab4b4002da1697fb4b4500e8f787a1d3b82ba17b8e02dbc0bcbc00b7be5a005e1d2d07400f68007bdd5003b542d3743a2ba003742bae807b416aba1dd007ae8154000e6c685a29e02d74bd6f00ea800f9785b417ba8a0158b5cb4e8b403ab42de16d2d01ef0b40b5685eee80756d01d516aa816aa8a015d0dd0e9d574002ba2ba2d7b7d0000b4e9d077c3ee057429d0e3db4003aae80eada00a2ba2f0b547f4e8e507f4e8e50521d39d07405f400eba07474b416a9d000e96ba00e8007a7683daef00b5baa05745ea1d5003db545ee5e743815d0e85b69402db4000006ea85aaf8ae801d3a2ba03aaeba005b6be00574b6aba000feba03d7416d15d002fb41edb40000eef179d2de07b54002de0b782ba05b438005b5d07ae85ee0015de05bc02de3dae8002ba7f7800b6fe00003eaed01d0eabe02f0002d743e00d8e8bc2d63ea074b4b68a6802d1d2f01d1d2d00b540074ef8074b403a3e16d05bc5e001da2be5b40000ae8b5d05743740e8005f5d2be02da15d0743800dd178076ba015d074a6816da2da015d0bca28016bf6e8000574ae8057c01d1ef70000
def x40 : List ℕ := [151] ++ x45
def q40 : List (ℕ × ℕ) := [(151, 128), (127, 64), (61, 32), (47, 32), (13, 8)]
def h40 : ℕ := 0x64d83c1b32c187c0cd066832e82baae80ae8bc583dae80574e87c179ba15d5ae8003b45003aa3b41d6e81f00dd0dd15d5b68007568000eba03ae8ae83a3e3b42d00000769e06e805bd5f1edbdd2dae805bc00005b7a8000edd2be00bca1d5f6d00007eba016ba00b7bfe00f6d01d73a000b6dff80002d7c3a75696aba00016de15d075d015d0b54057415d0f780000ba15d0756ba00a1d5ae85a00f81d3bbc0001ba05743ab6bda0002f76e800ae82f1d001de3dae80f801d5b78000000005b0aeaba2ba0e8eaad0aeb829f074280006e82c7457455ac0ed7c05bd5f1401d2fa3dea0178280001b74065d015b3a3405a7ce82ba1d53415d0eada68334068ae8000000c96038a680e9ddaa0eeba000d99969d7ae80069d3340e8e82db5d00000ae82da02f1ad5b6da0cd015d3968003aa3e5e2be2da15d005e029a505ef80143a3e5740e00e380eb8a0b54aaf87458e8e9df0003a5ae8e159e8b55d01474742db5d05f5d00005aae003f1d5afaba7000b5d3b40015d0bca6816d0a05e1c0ea8d9cb5d5700005b5d00b5ba015f0f78ee9d00e9c7ca005b47e754074b438b69d2ba1f3d00e8e800005741f01f7e00edd1f1b740aea80014e8074b4756d740074bc3800b40ed30dd56cd00016a82ba68065aaea2803baa1d3e14d65d002db55d01682ba74001d6e805b5d15b06cae8000b4d00000359e02d6e8074fed2f576f003aeb740016d70001b740a0bfba29bc005a5abc17436f85a001bab57abe002d7c1be03eee8e9eba1400000dd6e800d0d005af81ef2f000e800b79b341d1d00000ee8d0fb8001d2d2d62d5b5c5754ba0001d5eeda0a000f9f76d00169bc006c756ad3d55e007c0b41fd705b68002db68003e1d28585832c32c064b012c17c0159e009360cd069b600f4cb06d681d5bc0056e874eaba001d3a7b5d001f2d3e000dd07468df2d5003dae800b5f003d006a96d0b4bc7c00f68b78001d1632c15d00e596874343a5b5d002be00179d1d140574b780a1b7a1ef5a00e9d074f6da003874ea1dbc00bc57453e3a285a51680a0565e7407cf6d605f4002be1c0e9f17deb55d0a0070ae02c62c7450594e9474b400ecd02b6e800000
def x39 : List ℕ := [751] ++ x40
def q39 : List (ℕ × ℕ) := [(751, 512), (151, 128), (127, 64), (61, 32), (13, 8)]
def h39 : ℕ := 0x52e8d014d7cadd00006e8d0161a53405ae81da15ba015d0e6d8aad8740d8534306c341d01f2d74e80e8e8bcb682d000e9a374000ed0dd000071fb7c05d0fd0076eaba2807e8ea0562e82ba1d3340feba01dd3ba70001d3ba00cd053a002e8571fba5e00003e7c016f3e162dd001dae8075d01db5d002db6bb7805755d015f16f0f85ef781780aebd74005b400000ebd76f00aeaba02be2da1f2d7407a02dbc05b4000b5d01f1d03e5b41d3af00ebde03ab6f0000700bc00702f6dd002bb7805a7403d700e9a03a007ddd15bef7800004d001d2be0ecbe00742974001d1ba3ab40007adf81ba340574b781d56683db5b0015baa15d5057780f6d0f80000015d1b1b282b2c2a803a36f8015d0ae814b0be8743677c17d6c0a003a3e16de16f3e50006cae81d0d2de074b682d3a14000b552d6159b3500e956d0b5402ba179782ba2da05742fe005eb578169d5f400b40716ab9f9e8bc71415abad714dab9d7142b1b0ddd140da95d6b8ebceeb547e0b4f838e96802ba15d03a2ba15416aad0eabc515d07b40eade0756d000b578573ab6800e95d3e016a80b56857c03aad8b6000e7405741a0056af543ba156d01d2de2f005340b452d8367ae816f028001d2a8b415aad7156a9d7142b1b0ddf14159556b8ebd56a8b4169f0eee9401eba0747aa0b5685aaa2f3daea800eadaa057452d5005a555acea016dbc02d2ba03e00756837403a77145a7543d5e385e2a85673a3d1695d5ae80007af69d0383d2d1c75a7602ba0e8178074aa2d00e9d0a7cae8570001dd1597c02babc5d0dd2d1d0000768edd3a7c74b40017abab6807e039d0000565d00ba1ba365746800006cd968e80e868322be000d869056e866800acb55d0516ad5fc1416d5141d574055747474b5d00007416da002f0000a29b40dd2b716ad5bcebdae816f15da0768740000574000014374f6d380154d0015d06c6e807a5d006e83b68078d074dab05ae807ac3aa7d415d17ada2d000158075801d20e801ccb0756f00af87cdd6e807b6df41c050000b0b615d574000ba0aeb8056f8e996d000334a0343a742daae8071545aae8a6800001d57cf801aaebe00000
def x38 : List ℕ := x39
def q38 : List (ℕ × ℕ) := [(751, 512), (151, 128), (127, 64), (61, 32), (13, 8)]
def h38 : ℕ := 0x19553266c05b05b0134334037c33417ba7405f6f0000ae81b19d1ae80193aadba000d1656e806e8aea9a003d747e0bc7682fae80000059d36d9003641b15b14190cd9106650f85aaa3657a2a8aa0007cb6f03aadba0eba00074e8000eab7407569add0076d7401d7b5d2ba000e800007fd7400e02d6e82da2b747f6de0003e3b780eb7803ae8178000eba037456e8bdd740002ba7c75d0b54e95d00000fad74e85743ab6db68a00001d5d15d03a5740beda02df6800003eb6ba015ed778000b7874001d6e805ae8f6db5b000003d740d1f05745a179d02ba16a9a05e74f805ee1f280b4b5f0a0005ae80eb8eaba02ba1d5b5c003a742d72d75a0b5e80b568b4e85743a01e9d2f0e9680179f8b54bcb4505f680f787aa3d0703f5e0b68a2d38ed7c05af800005e6683f5b43b680beba1400e0fe9da1dae8017d742800015f2d2b74015d51785b680e85eb4b43a50145016d3b74005a1d2d7403743a574002d740a0e76d000fd69d2de0beaba1d00005742f5bc015d000003a1d000535b740005668beda0014b6680e9cba03f5a8354a7c755d00ef05b400000aebe00eafb69a5d00001d5eebf6f00057cbd6ba000005b55f00015f00a6a9741ba0000036b540ba07df00d9d36440af8076a81d1f1f05aea875d000006eabb42d7452e800b4bcecb15d0eba57400000eba0756d754add03a001d1d57405b4e9d16a87282d00075474e83a5e1d074eabb40074b45e0ae8700515f0aaa0006e8b5f00fdbc00b6f01d074f5d0e8ae8755d003aae8015d0a00b000014b007afab7407001ba14913660c9930aa5674d54395d2d6c2fbc000015b0682c1588e9c3d7c02ba06e80ed4742e8050680159240aeeb03ac326d403aa6f000aad6a99a00daad56a58a0adf016d7c00755b7405b4eadb6816f3c2debc0b4e85eeb40001d0d3b40000057c2be00005ae8b785e5b4005b4d005f6ba002dbc5aae8745342f3800016ba05bc5af5d2dae00000056a6cb45af80575ed3f754a5ef4000015d3ab6d000574fd69d3bc03aa016ba05e2f0b785e1c05a55a00016aabaaf801dd1b3a00ebde5742f38002db41c03657574eadb6816ba6f806c5b42802f1a50000168eb8e8d0dd16d740002ba16ba002ba2b6f802be07475df003a3a1d0f4001f1d2d03a5b4eb0b4000056c2c680534668eabe0002ba168005b6802be1d7b474acb5d68e9d03a7780075400074ad8e80007c000b6b7400756d0515d16b800ba15f1d29a0003add00756e86f8dd0e0005658092403a1915666064cd58ea8743a2f00ae8e8d8e8ed002fa68385aae8394057ce80000244d898a44d9aa80768740e95ceba19a0057aad54a7485ac0a74e1d1f00ae800016a49b0000
def x37 : List ℕ := [4831, 1951] ++ x38
def q37 : List (ℕ × ℕ) := [(4831, 4096), (1951, 1024), (751, 512), (127, 64), (13, 8)]
def h37 : ℕ := 0x15d15d05aada805986c98a3a07c0b4986e80ebaa00ae95974032e81d756d7400000005340d96c0005742da68036c74c574032a323628dd0a742834acf005a006d8bc7c51e9403815d03ad80ebe01abd85665a7e2d2d381e85000eabe2bbaf6807401f3d740516d0500ad85b781d0fad740ee869ba000702fa6834a00574283ba64ac56ad4002f82d23660acad43aae5a5a2a8ee85b68055501ed52b5ae80500563aaa5a7740683e017aa96968ee9c16940574571b53ae16d0bcee9d0bc5e0e02f74028b5cf6d5500f8ea9c17d5f68740bdce001ed0a6c74f80e969df05340754703abc3a15f00e9ba02d740ae805b43a00ae853401a741d5005a5b457400e9ed03ba63a7aa3d002d6297af0af787b780f5d1d00705e7a01d3e15ef0b682dbc141696800b585bc075e5f6db415d07400ae943ad14017d741d28003a5b6b83a2be03af695d0eabe0000eae85b405eea00074b5dd002b74001d2d742be7b6870007740af8017adf7800e96da00e81d03de1c680016ba0a5ee0b47455e00f6857565e1d016aba0e74075405b6817ad0bc15f0740039d331d2da0743a03b0b4aa5a5ab415b0743a1d52bbc02df79d03a00005a5aab42de2de005bc2d006caa7aa057e5557542be740016af074b5451685a016ad0b54e8b4e8bc02d5afc15956da015ad0e85bc0b4b6d5501d3a2f0bc5740000bc74673a3a007d680005ac0c954b4b455574168e46af5c325075ce9d01d16d55ae82f0a05a01b1a1d06ccca51dcd0683402d50b45a55a1d4d07403e15d0e816d05e0b4cb0536665a1d7179d05a05003643566490350e80d974056e82b342baaeda0002d6b5ba000ebb74ae802dae80bf8e0f7801ed742f70179eba1f81d16f3a075683a7c5bc000b457402be285f4b78015d0755d002da1579fb8bdc16ba51dd7db40a0ae875c00e002d3be5757801696d0ae83aa01faf0bc0000001d09a1b2e816d6e81d3a00006e8adde05b5d0bc0015ba2b741dd57c03747bc2d7415d16f1400007edae8007785af85b5d0002ba1eff78002df7807bc0005d0bcb7ba5e0002bef80503eb400f6d7407b5f00af8b5f0001ba16d5b68005eae85b68016de003a02d7c00005ac86d80565a1d2931b35068f5d00b4fc02b2ad0e96d03a6ea80ea800193199a0e80da95796a81d0b4aabc16aabe01400
def x36 : List ℕ := [4831, 1663] ++ x39
def q36 : List (ℕ × ℕ) := [(4831, 4096), (1663, 1024), (751, 512), (127, 64), (61, 32)]
def h36 : ℕ := 0x3d2419016a9a50059585eb42ba032664d432353663556500ae8b4ef0b7b800565b06e95f0001ba2ba1d5b78000001d50162c4e981e917aad62da07400b33a62b1b50d9e81f16ad0b474a2d07e2d000dd163a5002d7c3abd7a8016f006cb55d077c03a5e5bc517806e96a80ae8742da2da0163616b0742d7c74740016a9f2d001d2ba0516a9a005b42874a05a5e2ba15d00747c3a02f39b3ba929d0f4ae85b45a00bc0bcbc0ffd072f02d60e7c0acae8a286ce8015deeada00007a036c2ba5016d03ba3b929594ffd50050b68ee8a7741cb4f42d740077400f4ea57407c03d5002fb437401d1d05b6807401686d0778e9803bc502f7c2d3740e01742db40145add0074dedb6dae81d1d2f528b4742979d2d178000003a80a159d034000d2ba6057c3ab1d07405bc3342db401d0500e95be0668b6f000ead7680add076e8741eaba2d5a5b400eb8002daf9d005b683d743e0f55d16ad05aa00b5d0e8169d382da2de074bc168005b5d0e80362cbc5ae940074eb5eba00bc03a7740e942f006d5d16ba007742f05bc5eb7d002bbc14707ae8740b457680576800065b03aad79d00d969c5a3ab40eaba01d3a2ba2f02d5aa7bc16da0f402ba3fa05bc57ea02d057785b4070016de7405b45b43e1d3e169ebbc02da2a8b6daaa0e2d74002f2baae80b5d0ead00b5e8f5c07568f54000281d1d0b6d00b56f16bdaa1c02f5e16da03a516d0ae80515ba03a178a2d75405b47be8057aa0e0adba96abd0b5c2d00ae8a3aa680e81d0eaf15da02db4016f03a1f9d5405742daa01ff0b685e1d57c0000006c3a3a1ba1d02b7c2da0282da2f755f00aea87aae8bc000e9dba05a0b7802d741df01d2ade002ba2b742fa00bf8e1ed500e9f0a06ce8363a3a00e8efa002b77802de756d0002d2daa0000b4e8e852e80346d85ae874016165a2be00e95ed0a0050ead2de0f816f0b6d003e3a05e57556ad05a7477c574003a5a7a7405a57416aad016ba145a0b55d02d5516a8b41796ad0bc0b5d682d1400b680000edd355d00668755d05bc5745743ae000000246655851d015966283258b3a01dd0b5f03a07e1f3e34dd00002b6a14ee8eaba02f565807c00b7874aea03a5ea1d00ea8bef7b400bd5d969dc3b38064cc5a8337c15c00746aba000e75d000
def x35 : List ℕ := [9661, 8191] ++ x36
def q35 : List (ℕ × ℕ) := [(9661, 8192), (8191, 4096), (1663, 1024), (751, 512), (127, 64), (61, 32)]
def h35 : ℕ := 0xdad33a063c2ba74514196220db30516e80dae80032b4cc1b1152236622ba0e60b6986cdd9698b681d00535b005ad83aad801f2b62d5a3e00b568f8179781d3a16d03f5ef45aa000016da16ad2d0057439d0b6d00bcb6d07b57fe0005aa02dae8016ba2f016d16ad3a01d57402da2d5ee034fda00016ba0000296c00b6c059a00cd2d7400163aacba0601f19a0eadebdef00003ab5d016da074f78016ba0ae85bc703dbc003d7405a2ba17801d2be0b56de05b6f74000074756f00b5d5740015d001d03a74168bcb4abcf85ea2da2d142ba0e81dd0381c5b6ba00bc017800eb7403a7b6f002f3db4077c5ee00742d743aae8e8017b8005b6816d5740ae875400e02ba000ae960b5d0016adad05b78003add003a6dcb56b6005af816f07578001b2b3403b6e8057c0eba03b43f740e003eaf815b5605633aaa16b0a3415e9df3da007a006ca516be0052c29781ba0e978016bd1dd0ad836b40b785e02d74f80bdc00b7857402b72d0bdc005aae8ae81d2fa0178b6f03abdc002f7be800574b5d01d2f015f00fdd2f01c0774a687cef968002be2db40ed0ae8e80a00fad740007001baa5f0029668017c1bae5b6d01681d2ba0500ede05016ba2ba19603a741d33aae8283a6f5de014057cc3d76d74000af6ba141cef0b7fee8074dd01c0002d740f78b407b681e82d00b680000dd1a016742be02d3a7c07d5d2bb407bc5b5d00fdd00003bbc5bd6a80b6d05e02f5aaeada70017f2f3e14774002d577c3ebe8005abc02f2dbc05bc5abcb545ea2ba0e800ae85ae81682ba0e8005f5d0016f574ab402d5a00e00ed16b83a003b40b41794b17b15f015d0ae874e80007002ba192c0beb7416de0757ad7000016ba03a7f781416dbc02bbc16f0bc17d756d05b43e0ae80f9c3a005abcb54ae8a7b4168005aa05add00e99d14ee8bc5ef5d01eba00bc3de15d16a80b5d002ba1685a00b5f005bfa8574280e0768b541d002ffc05a3743ab5ede0003e7b6f0000b7babc1edbc1c00001d1d0b7fe00eaf5e5bc2f3da00bcb5540ae8002ba5e145a000069d0af9801d3fea06586680e96de00ea8000
def x34 : List ℕ := [487] ++ x40
def q34 : List (ℕ × ℕ) := [(487, 256), (151, 128), (127, 64), (47, 32), (13, 8)]
def h34 : ℕ := 0xf8d5910c6c4454675ccc50c898cd98a646666ca1558db07415b0dd0dd52d7415f00075d02801592e802d003a00756be0ead16832c0002d75680dd0b5d0e9f0fd403d00069e868f8159d56e807569d2f2ba1d57540f540155d1d3b400a001d0774b00af4b5dd02d0366f80acb4e81f9d0e01d5fdd0005f5d0000e803bcc526e86af8a3805d17d6e8000c9d3a383a66ccadc5a5e7403d00e9ab51d53a0b4a1d281b32d0e3a7574002dbc0ea8755402b29d3a1d0ead00e83aa3a7a0e941d3a500740747c0ae8aeb00068b5d05742f50039dba0ef5d574003a73a7574001e87ae8755d00017aaf3d502d772d2b32baa2a8b6a8178ea96801d51d35ea1d505b78503d03a3aabca0015d0015d0f6d07c1d557405741696f0741f05a0aea85a006c6e81a0b5f00346e8b4eada00002be0037400e800ad9602d3aae86ead601d363ae1960e82f005755b007ded000003a1a52d81ba7c074eada074ead00000757934ad80775787e7ca00003743e7da0015d56b540e8b686e8ae81d7747403e7cae870000563e6e801d3a15d0e8e96800b78179e8bcae800b5681e82fa1d5a0b4ab78550e9c0074e83ab6d000dd02f61b5a000e9d1d1d03741b003e1d1d282802d3566682ba2adbc015aba0ae8af6ba000740b578abd8a5d03b45ee85005a57ae828b5d01d05b45016d16de028f40ea815f1daba382d740b40e8b5ef052f5a15782be03da2da7ce80e802ba16ba7016f00dd000755ba03baef80bdef1416d16aba0516807aa056f815da02be0e9d3741c0e8e8e82c7c1f0001da1685e7402d3a006c0ae8ae8b6d5003e16aa9d56c74056cb4159400b68ae8053a07a6cb433457c014f68f682d5741d00bcab43de3a0e875a0141dd795d0740281d2d2d50169ebe0ae80168b4e8b783ba7400b40e8575f0057a6829a0ea8005b42f3e1d02d0ae958b4003e5e5eae80f6f03a74a05aa0000091d0347c1ba15d7400de0eba1ba002806ba0503668a1b1d5740a05bca1d28006c45483134016328b06e866806a9340dd0add016d7402de016de00b6ba02800034cd0e89a0d9a05b40002d3b581d02b3ab5b0d00281593285af41d73d2874ae8140af450056a16293330b2640a2b7401b6ce805b6fe0a000e9d668180d2d2c14005aceabbe03a001b33a61932b5168741652d28b45a01452cdd00cb5d00d074a2d71415d0ab57af0280a4cdb1603b7407e2b36680b56d7015abaa003aa2b31b3516a9d17af178b4b685b40015ba01b53aa0b4e874e8b5d002b62d3a61f0075c7ef5415d0ea801661d2aaf0b6f0382d2aa802da2d3a2d2d280b45aae07569d2d00e8755416d30b4c6c6c716a9bbf73a02d5552f2874a00acb5c50365a51c9c5e05a67ae802f3aa0705b4f4d001594bc0b545179d0b4705af68b540b6f00b780b4d0fad0075ed70000dd3a015d143bc2ad76df000f4b578006e875e80e8b58e5a01d53a0ab69d541683a15ba906803ab19aabd1559543a732c036b42da1da05ab56da00b568016af5a05a00553a4339d61475a034b41468e80d3d7403a03a055a73e16d0052a355362912b8aacd42c29d01c5856571d1a0365aac028e0b43aac7402d00d960a0dab920d00d0afba00e8dd0bdba00e8168e8685a50000
def x33 : List ℕ := [103, 61, 47, 31, 19, 13] ++ x46
def q33 : List (ℕ × ℕ) := [(103, 64), (61, 32), (47, 32), (19, 16)]
def h33 : ℕ := 0x32c31665d005ab2dd0000cb5668003a2c4940686c900e91012665c160d05652d38cd740000a5f01dae8012c3aaf81d5755ba5bc00016f3ef02daeb4001dae805756b74005ae9d000f6d002be15edb78000075d00001a5001aadb666800775d9a0a68355d3ae9781d002ba5b78015f000001d7400009e0b5b63d668ae8b4eba0b59340068016d34052cd00be0dbe1d3aaf80015f3ab6d740000fad7c02f1c15d16de7474e0057402d6e80000068fd00003b4575cbaa1baae82ba00014d3402e829a2f7ae80755d05745a0016f02b3406e819a16801b0d37c00aead7c003a0068cd00dd05bc7ae805ab6816af0b5fd16be00017af056e828016d16b87e5bc5aae3e5a2da0e00bc3aae81796d05005eaf800b6daae00701eba05e5bc074b6abb405bc00a07bdd005e7474a02fbc1d0b68000aeba039f50ed141d3de0abd79c1d8cf542d75b5d001e9d551d0e9d05a74003ad7a1680ec656a16badae8007451aaa73a74002ad5a1683b296855aa5a1ba0e870159942d2d5a0574002baba0eabe01e800b0003a3a6e82be3baae8001b5268075eba01f5745b4015d15ba028755400ef87aeada005b680e2da28f541ce9543aa000000960ebadd16d0eaba0ae8b4e9f000000aed2e86dd00012c0f94d3e3de1d3745efde000005a7578056f83af775d000dba06e9d5bc001ba5ae940074ef803a5a5ab4741d0ae83a528b4bde8000740001c0574d0074ae83b40ea9d2b74bc00ef16ba0f8000174179f82ba0fe8b4ae81c01e9741dab4001ba756f001d2ba3a7402b615d016b9d07473802b60ad83340016f15b03a000000af8af865ba00b5b1d015d5b4d740000015d1d2db5d0e801d386583ae943a50002b63a755d01ed005d0e74aa34006940001d1b40032c0d0ba00eb2f8015ba1d1d5bc005ae80bc52e814e94ba06e86ef0b400576db4002da2a80b34076d740057400012c1baa5d0014dacd00035be015b0ea9a1ba0e95d0000ef0747540e95d0005aecad82d374280ed5d02d74169d5b6d00007541ba0575780000ad8edba00b680b5d01780f5d0ae8001bab4d03eb5d05a2d743aaeadb6d005e00007450007a74b69a000006ba03abedae801c003ab5d03a2db7838000000dd0d2b268005adede05e7ce0bedee81f8b400000f6ba683efc0000066ba0006c74b6da02b2e800029668036580586837541d00dd001d3e1ba169d29eba076dd00001a1a2dadd0056e85757802d5e74bc3a5b6ba0e8003b5d0002de2ba1ef00074b6de00001ef0e955d0df001f2de00015ba15f0074e80dd06cd01add002ba5b5ba0142f7c000e8500006ea9b0574cd002b5743e668f6be0003ab5d0000be3402d36c1a37c0e806e8f99741b3c0ea8000775417438000d29665d0016da057403a5668ae803a5a66803aa000b72e8072e80dabae80ae9ed00e801d740000b30d01624580d84b0a093a605d03251b38685a574534003a03a00536802c4aaad8005e7ae80adba00ba1ba0034beaba2ba000a1d6e8b55d0a05745b6800005d0eba00ba183ab4e80500
def x32 : List ℕ := [751, 607, 383] ++ x33
def q32 : List (ℕ × ℕ) := [(751, 512), (607, 512), (383, 256), (103, 64), (61, 32)]
def h32 : ℕ := 0x3a2ca4d0eaba06e874ebf00e9d574016af0f8d3340179b7c0f6dae80001c5a53a74315d0e6c2f0e9f0b5415d0abc16d0ab54016da015d5a003e5b40b6f015b3803672de2d0e2d0169d0b43740000006eaba01f2b7415d15d2ba015f0007685a6e83d75d0001741edb400b681d5f782da005bc7402d000747d6d15ba03742dbc05b781d57400005eeba0002f1a3b4016d074ba00eb74015d0f9d28179d03fa0002f535ba000eba0f5d0fa9a2680002de6ca680e8add000159602baf6f7740a005e7400075d05b59d70aed0002960acd985740e9d3a01d1d0bd5d5e0005ae861c0acb5d0000ebba057696006e857431d0e85bd9a374002ba075ed00d0016ba70007585fd415d1780000002c6d4d05343aae95f00003aedf0033c0e95d0eadb400fadae8005d06e81415d6e800ed0ae8036e85bcbd400658c00dd0755d015d2d7400743f74017874ab41c0d8b687eb5680b68b4b5f00acead74002da0b68002da16af7c00ea685741d00f41e9a07b400edd01f00f78747c5bc502d05e5a15d0f5d05745b6800f4d057456e801d5ab6f2f0e8000bcb6d740b4005ef78b5f02f140500f6ba005a1680000074b6f03a53781de280a5ba005d076d1416de28ae801db680b4281b740dd37c5bcea8000dde1680dd0b579c01de169d3a05e3ba0f805a74e80f803da740bc16f7402a80dd3745f5d00032680dd0b78ea80ae8ae85e740ae85af802ba005ae9c05ae8ee82d60d8b687bc3db680b6d05a00282d743abdf0017be02f287ca0b4005b6875795d00016f00000f8add280bcb78015d0bc0adb3800b797b80b6ba01d2f53a7c3e0add01d5e00b6d00a02d2f6e82de2d5ae0000374755d003a740f4b280d00e800a681d74074e0015ba01d0b4da00003a19a2f162b51d1d03a16ba0e16a807402baa5d01d7416db5d00ae8b55d05ab5d3d00280000535ba00503bc1d003670d2be02dec64b0161b57414301d0001d740e8dd01a56e9d005aea97400752e83beb6da00005bd5d15d07cb4b4b7ad0000077857429d003740001f3ba3aeb6b02baae8003dec16ad1d1c03af3a07d4bc1d1d28b40e9c5b470574574001ed2f05afcb407568017af0f5d0380af8b4e8f85a005e7c02d32de0e695d14179d5016f002d00000
def x31 : List ℕ := [19423, 12241, 8191, 6121, 6007, 3061, 1531] ++ x32
def q31 : List (ℕ × ℕ) := [(19423, 16384), (12241, 8192), (8191, 4096), (6007, 4096), (103, 64), (61, 32)]
def h31 : ℕ := 0x76ba01ba2ba2b7c0df17d0001b1743b6be000297405d0dba16da00076b7400eabaed002bbc3a502d552ba1543a1d0f781696f0bc3b80740003aaed05b7ba55005a380b5d0500536ba005af8755d074b683d740002b7416aaba00075d02bae5bc0f8016da028bd6d07ae80000f9d6f80f6b7405e75f03af6d05adda00380001dbe5ae8007ed74015d57457475d03ba3e0000b6a87b6d005742d51d3b40b54007a3aae82d574000007aed057474b6874b683a3a00016f07400b5d3d75d0000af8b6856c01d7abba1d41d5a1dc5ea00edd6b96d0742f700ae8e80b541d7746807ae805bc5b40b685741d505342816d1417ad2d502ba1540e869d74002db6805ae81c1c05741d6a8000b6d74016ba57c74705016b816ba0003b5d016ba2de16ba028015ba0b55f0b685b6816aba2f5a3ab68002db416d00002ba00ef0741d00bed3a5bc016d16ad00e8016ba15d169d0005a2da16ba05abdeda0140006df02b7407569d1da140159a05e747c5b42f1ddd28a001b740ae96d7400143a576ba00e2802bb6805f54b4b785a005ebc3a5e5f7817805bc0074f6d1e816d168001eba0003745743ab5d00f5403da5ab68b40aeba016a85016da16f002d37457c02dbc005aaf8af805b7802ba2de3be2f7016d1ef17805a5ab6da000e978bdba00ae802d7477c0016ada1fd00f78b68b40bd6f017b8b78007001f5a747687178037416ba02ba016aa969d3e05ae8050e95d06e802be0e8b56ad00b68015de285ae80e9db4015d2ba02be0007015d06ddf01ed0743a1ebdb415b740016da05a2d5740b781d5ea05003ab7815d0b56f3e3f02da2d0016afb40703d1eda0001ed3d743ebc00ae81c016d6a5a5bc1d000b4d001d3bab6f000014db400de16b7406caa741d295d02be2d5a050016d3a5574005a00dd5af780077c07bc016db4d00b6db680001eba06c696ba0001b03d7456d9797802f0006cea741d3e0e82f1d574b68000e8e8756ba16d0015dae8016ba015d57401780505a3a000
def x30 : List ℕ := [487, 383] ++ x33
def q30 : List (ℕ × ℕ) := [(487, 256), (383, 256), (103, 64), (47, 32), (19, 16)]
def h30 : ℕ := 0x5acb3400eba03a5740b1d2ba0ae85aae800b5b01d2f1a00ead0b56877ba00d80363e37400a0032c2d3743a5d0000280a6be05ae8755d0dd7402e800000eadfc01dadba06e8002d5add03ae8017ba0399a2ba1d5ee9c03a3a7007add01ba0b5d0002d740d15d0bca28003bc2f2c5b45af680001d402d31b615d7037c775e8029ae800a6b74006b740075f02ba2de002d516a805a3740696f05743aadd005742de0e8ea805741f2ba1d006c5745743af5d0007b4d002be2de2f7f7a800ae85bdd00b4002d3a2f179d3e001ba01d2bda741682da2d1ea816d0ee0001d7ee9f000e874eabe001d3eb5d0014d0b5f02d741405b5d00f9ef03de0005bc5b5d00006e82ba0eb0343742fb68b4168000e9ed740e0ae856e80003ee80e8f82ba0755b34001a1d2d5b68005b42d77c574007ae941c00add1414dd00add14e0a01b2c166e800e9ba019a0ae87cbcc7d5d74074ef8500500b6ba001c03b3416ba05adba0029a1d0016d16d74000acb0dd005e2d53aa3d1be02f15d5b400178a00f69602adb42d0001a2834005ae87d6b2e8056eaf0074f96a96aba00b5d02d700000eead60fe86d8a6d6974050eb740000dad6f80a0eb7c0079df7b6d00039d740755de0ae8015d16bb83aa07541ebe1d5e0140eb7401ba1ba2dae8016dbc05e74ae80003add003d6e81d668016d000aeba00e9dd1d07cf78000b556d3a70b40574e9c00a2b740bdebaa5745740006e8005a683a77345b5680001d3874b475403ab6be005ee16978ead740000003a5aad4075d03a74df02d33400179d361a2be1f5a00140df02d01eab2c50dd006c744b0cb3e007415ba16f5ae8000edf56e80073ae81eda2f2d5ae9eda1d3a01d000001d3a6de82de2b740b400db16ba0169eb8b5d016f0574038076f05ae9dba2f0a38003db681d5ab56f00015d05745b6807e075685e000574e81d3ba1d500b56876a1d383a15d1855a686e875c0007475aac6d4a05a756d001d1c75b5d000ad8c2d53da6f83a5e000505745747a03ab78000d969d145b4143a016bb403b5d00fed385e2d1d5005b5d50002be15d3e03a741d1b60f6bab780007b5c5a3bc3db403a00b7945aeba0005745341eba00eae9d3a2f3aa16a8005b4000f8f4f5f03dbeba0ee85002ba1d3a02d5e5aebc03a5aab4016ba5b40e8001d2d00ae95d0007b78ae8b55d000e9ce805f6db4001d2fe0000b5b8b47785b68074016f28b5de0000056d800
def x29 : List ℕ := [4831, 151] ++ x33
def q29 : List (ℕ × ℕ) := [(4831, 4096), (103, 64), (61, 32), (47, 32)]
def h29 : ℕ := 0x16624193a0d0e81b191a86c741657b5d7400b6d0000db0b58ced05d03a5d001d6e8005b43740eba00759a003be0f40015d1432136059c12232154ad981a28f815d16d02e87681ed74b68003a0002b0d01224412a931d555156b75d00016b742babc00006585aabdf0aed7400745a074ea0a01b7c03a005a947402e81d340a002d5d00d385a742cedd0001d5e1742b3400016f00dab6c00b4d9926800b55d740048cd15d00695de0778aeaba0001d3aeeba003b6e8b5de00075d03d7682dae80700e8ed0b6f00bc05d0bc3a00000df058dba06e8b5d740002ba2f3b4516d15c0aed0374516800e95ba06e8b6da0007742f5b68705b5d000b6ba016d74000b5d15d00015de0768b40a074add0074ef0e06e9d05b5f03745f40036e85755d5a28003742f5b6a816874000df0aeaba6002de02d782d61fb82d31d3a18745b45e156aba8b540b5545a3b68168006d79d01d2d0e80bddd5416d17ad74074bc50e94003742daee80016d62ba02dbc3a3a5b781d5a05b4e2ba1d70b5d282f0382ba1d57402f77c05343aa00000b6ba03e5af875402ba19403a01b3ba03a5f68077c51f80bcd5d0c3a15b51ed075b545af5d001d05a755d000bd6f02db40a1d7ee802d3b4574017801d5b414bc0db0e85ab5c2d5f6da0000b5d7c0075b6d000f6db7d5a0000e374c2ba005a74b6829d770006e8e5743da0beba002be2db402de16bdaa02f5000741930b0e968d3a03dae8001d62b3a7405743a74e01b603ef5d016ba0ae8b79d1d00015ba00eeb86dcd9541ef16a83da0ae8b4eade005abde81780754d07ca000e9b5a0f68b55d0029a1d50eaabe2da00077c3aa03742da077168b7876ba16be000382f5bc0b4e83a05a14000e8b1ed7c2be0001ab4be003e3ae80d32e80d34d003b540015d3e0754ba076ba014036df005ad6f807cfd7403af785745a6e8000001aaeba02ba5b6d000e96db401d07c00159a57400e8e9f2da0e9696ba1471680bce8001f2fa1682da3e05e003e3b680e8d839d001d740bcb6d050015f7c07f5f2de168015f2da001d28b416d740af805a006cd534006f96b74178000f943742f5bd6f0007401d1baa0a000ebbaa28500
def x28 : List ℕ := [37, 31, 19, 13] ++ x46
def q28 : List (ℕ × ℕ) := [(37, 32), (31, 16), (13, 8)]
def h28 : ℕ := 0x361261121012320c90d548236220936058667c06d42c4d87415d01a1d0695d7680a5d02cf856581d15d7403ae83db5d00f9780000000db6547a6dba02bb43a668755d00014dae80000b2ed0005b699a1d37c001be16d16de00a59dd00b6852e8168363e6e80ae8500f78e83e000bc003ae82d347f5da0b6aba77c002d5bceabf5d015d0b783db5780b6d02d74001d2d00005e73bc5a74b6ba001d00015f000001ba0b6b740075f05eaeba00eb7400dd02ba1f807475d01d574dd00000e802ba57403b87475d02d740000001b3e0742d6dd001db5de0005a5d07696b80006ba07ac3d3ba2bae8000ea95d0f815d1785bc00b402d015d0f8bc28b5d1343756f0000005bc51be2960b55d03a745eb78001a3740b6baa5d00029741ba3a002be0757daa14074ae00015d1b2f80afde0574e8ae8bd6800005b2c0db6003ab474f82be16be1450074bc5a3a57402ba28e740036c16e803a5b41ebe16f01e82f016f70f785f405aae80f81dc1c4b1d03b671a000b6d1dd005742d5f5d0000524b00b559a03a6c002cb456582f7415d001d2da17802d7cd01ee800740d1d003a5ae8003a56c1d0000d092c0ee9b1b516d75ba0001b29d73a06d9a01f5b6de0e8a003400000d2d6c687cdbbffeee0b540000058d97874dd0eb6e8000292496000e9ebacd05b5d1d2de000001961692c05ea7c756d002f0774a2d0e80000e9d3a66800fabe2ba1df06e83f3a0dd00afbf050000ef8ae83a05eae870e8e9e802d74005b401d5b5b7c0057400b4d02ba1d05add0001d5ee9d740756be000000b5d3a07474363a70e800755d3aae8000562b62da0b4af83aeeada0001d1d0f696d1c002be0eadb401c02f5742dea02f5ae815d000001d0f83a5001965a0a681ae580e057402b62d6c0144906000005b69b309a1daf800003a3756d7006ccd049340000b50004888b160563414dd07832c5816892402580a5874e8757be1d16f0e000add0374382da5d06e8e8e95d00000174000e9d2caebe0356d7403ba00075f03d0002b340f4e8d19a57000e83c2d74ebf8fc0001ae980dd02ba002cf81d197c16ba003ae815d0f5be000732c00dd2d001742980b596a687dc000b024816e8037c0e83a7dd00a006d8aae8a5b7401eba1f502ba2de1680057c7007681340dba01d7405d015d5b401bb400b6ade0143656d41d07755d02d500aea9a653aae80e8ae80001d00aceb0c2d62ba2ada3d7505ae8005740e99ed5147b5682d5ae801d6ad168735780705a02d7450af5d055a0e80574550be8a3ab42ba007c7403ab6d05a7403b741c06f8a2807415d57401d7345ae80e9ce8a68b785a0016a80000168015960a536680acd005658006e8ad94de0002d28e8ba0df2bac01d0b1d3400ad6940d074b6800003e0b434a5d001d52b2e837402ba00a548b0e986a1d6ba1d3866b7c000075ce9d03a1d50746cc7416a82ab6070e98e95f01a0a680e1d36c0b78b4016ba03a0668719a000ea9f3aadd01ed1416ad03aa02e85a1d1781680754bc334000
def x27 : List ℕ := [73] ++ x28
def q27 : List (ℕ × ℕ) := [(73, 64), (31, 16), (13, 8)]
def h27 : ℕ := 0x9318d1812645160d4523a1f6dd000a7ef68a1f2df4f0efba500003a5d075d3402bab5d5ae80001eba00003dbc500efa9b6d0000960e9fdae01ba15d5b400e96f1681f1c16f16b740000574a683a03a02da1d740002d7b5ba0382deed0057c0dd2db6874f80001ed2ba2d000e037451d74074355d017aba1ed77801be00afba00ed000e83a000cb2805ae9415d0b45d04d9d574050342ba16ba60ad8b4ea800001ba53402ba000580296134374e8000048b06ccb00248c02424496001224b01340b32582fadf1403a500000d02c8124d0012c519d274c02c69bba280a6abe01961d56e8034bdd01ce94d00af81d1de000004d0cb5755d000001b343a74af85b5b2d002dab782da00e9c000347680001d6f40ea9a29d3e1d000d3743e755d5b79d1d000000add05743e37416ba03a577b68b5d005b457417ad169d02f500a002be3a7add0b6f00001d1da3a7401d5bc15d2d7a00e96bd00005bed74000001b74069f57437c1ba16ba0f8e9c50280000d28b0366ce801fa000911b0c8c98a3452a5634c51d2ba034016d74dd03d7415d17adb68382d000074002bec0aca5982ca6e83401960b003a742be1f05741d179ba0e8b7801c074695d5740ae87d78014d0b5d1df02ba0e870007ef9d1d3a5ae800e05755d00016000032c60cb02cae8026806c48580754d0ea8000c8d4c74c92140a6b0a05b0a363640d0169a3340017800e802445cb15d0dd0145807b340048d94d057400edd0a074ed740032c1d07575405a6dba00655d02b354d0006800ae83aae875401ed61402a801b65801d56e8342f800065819a00d166ce801b6580d32c3aaf8000d960165a0d8583a5037c02ba0e802cd02dbdd5003b79d5000d2de7540f40057d5da0029a1d003b6334a000ae857781ba29ae80fbaee8e9c00b5d00000a5d01ba3be7017be076abe16bef6f1d2a8005a0016d76ba00005f5d50bcf6ba003db6d00ead0a000f783a7e3ba5bc00000000
def x26 : List ℕ := [383, 127] ++ x27
def q26 : List (ℕ × ℕ) := [(383, 256), (127, 64), (73, 64), (31, 16), (13, 8)]
def h26 : ℕ := 0x1b1950c92c0fb65d015ba29345b78000000dd01616091b640458b72c9a00002cb5ba00ed15bac0eba002d6d5d016d774003e1e16d15d0e9f03e5747402b6cd574001ce8fbdb400e978705e74b7d00000e8015d16db5d74000f876dec003af7945a57c1c74b680ae8b4001dd2ba0e16d717ad74003e1df380000e83bcb55d5007b4d5d140b47455a3a16d003a5745e05b402d2d1cdad074ae803a5e00b5787740bc07bc5b417800000001a6c83a637456686f802976bb40000add03a0b36e82dbc005e745d076ba0037415f0ebdae875c2f000b6db6d340000703ab6d00dba01d1b068f8ae98000d0002ba0358acd99a28b6de0005ae80eaba2d5015d169f050cd055e001b1d3af6b002ba01696d601a050e815d5be8007c2ba385ac16979d0dd003ae5a5a574e3bbe005743a74003a3a1780036a1a0d1be06cb5d000b1d2ba074b4000169796af1a005a7754281d55340a7b682829a0000fd25806868dd03ef6d6dd0016ba0b5d016f7ae83a00000001f0ba15d2ba0015d57c15d0f96f000000be0ba06e83a6e83a51d4050000cd0b5f017daf8007468ae8574179f5ef801d5ae8ee96d003a71780003741d74074ae801b15d5500002d7752cd02d743a003a3a3e3a5a57414016802c565343e00dba03a7ae81ea80ae83ab680e9d682d5ab685ae800003a7bc16bd7402ba3db5da0002f550074bc5743aa03eb5d5072d00aa380074f5003eda0145747c00b2d0000059dac4b0df0324d00006b3403babeba0179d2ba05a5d0059a03755d0e9d695d385a74000052e85b4d003ab4ead00052e82de0074e00db1b3815ba034ae805bc2f5ab68000000eeb80df0b56baae9a000a5d06eafa0000bdfb54002dd02daa0a0dd0b40ac57473a16f1d01d5a3f5ab401ba1dc51ce80005b68b55d36582ba668000dd0e9b0ebd74015d003aae806ca57eba00b5d003e0574d015d000e9ca1ba1ce96f05eb5416d0f816d0b456000002d5a6ba00b6d07ce81a1d0fbda005742d7a05aae8505b45aaa02da14001697403ad940565832c0b7a05a6d87406d68ef81eabe16f005ae85a001b5a2ba0b56aba00b6d0ae85002de3a7c070002c5742d742d0140a681d53aba000006cb00d8cb0755f005743aa015d1a03743ab6f001f7b6d00015da05ee2d5000002b342b74006f82d5f1fda1db5a15d01f1d2f3800002e82dd0fb6e8003ae8000b6fae875d0005ae81cb5f80000740
def x25 : List ℕ := [1531, 743] ++ x26
def q25 : List (ℕ × ℕ) := [(1531, 1024), (743, 512), (127, 64), (73, 64), (13, 8)]
def h25 : ℕ := 0x56c864893416ba754ba000001b3232db0374012d9a00076b6f8001244905960039bdd00669b6cd00056dd3f4d00069daa000006e81a7c0de0f82ba01c01b66803ae81d3e5b782d33415d0eaf02d29f3a16aba1f02be2f5e005b681d007ce82dae80b68005eb4000f4e834ae82de140ae85a0002961a1962be006af6e8b5be00015be0b6d07b6ad5ae8000b6ba00ab5d0000b5d3add015f5ebce80000cb7c02b6f80ae9d3ab5d0001be2d6e805af6b74015d002d7c07ae83d740b56ba0000003dae83d7415d1ebe016bd16ada00014ba0beba015f074bc005aae83a02ba03a7ae9ed00002be5ae800fdf0f95d05742da0000bc1a002f77dae85740000375d00ead76e800a1d9a002da74340dd0e016d53b7403aae82db5d0001d5ae807aeaf7c0b5400f7daa00016a9dba01d57416b74001d5bc1eba5742da003ba3dbc00016bdb4000000af83aa6d03b69f3e00502d515d1d1a0edd016a874b780f814001dd03a6dd032f814de0aeade01f3e0005bdd01edb5f0028b400b5ba1d3a74b40006ba05a1ba00eb40f8075f0280b1de03e74acd0002b76be0016beb569d2daf5d001ed0a6800002db45e05bcac6dd01c158e9c5ae80e05b47000dba0002badd00e96e800dd0b5ba01d3e756d7c0003d740a683e3aae8e9680016ba1c0001d5ab5d0e00ef81c02fb6d003e5aa3400e9ba0700ede00e8000b5be1de016d3477c016d6cba00293436f68ae87c2ba2ba0b4756f0179d003a3a1780001ad80005eb55ba0035c3a557682bf68001f2f6e81d00029743a6e85ae8179f0bc03a2cb5f007b782ba0f96f3e500016be028002b741d2ba1d7757daeda00003e0002be1d5b685f787aa2ba2d7a0017de1eba0b68b5d3a00000283a5bc0d1d074ed02d500e8e9be00001d19a1d5b540006cd0002d3740b6af76806eada0006680535f0034668756de000734575edae80003e1742d00001da3b6e81ba0036e82ba5e75d02baae969dd000b5d0f685e02ba000000d947ce75c02b340e8005eb5d17c375ed0000db668014dbc05bce9f95d000ad87a5b45b403de2d1d574e9ff5ae82be00000bc02ba0000eba1b5a1f55b43e000d6058e8dd0ae807474eade0001696af0b6d005742ba05745742f2817da0ae8f78ae82f02d2d0000e9ed01dd00b55d01d5740ae85741d002f56cfc03a5a5a5742ba16d0f5c02d5005b5d015d38000e800ee81d1d57402f3a5b68005a6e85e07c03a1795d16bdbc005b4005ae81d5b5f000f6f050ab40fc0052e83b4b4002c8363a71695d0b6de000e877c0077c02d2da16ba01ef0ae80003ac9a0036cd007474da9d3a2ba00b68ae8745b42d3a7405e74a00016f363a700a58753a0b68b780ae81dd0074b5d00b4b7838002d4ae874056c37407474af80bcfc01d0e8e945eb6802ba3a005ef85b4e9785a003a3a003a700e9d16ba0bc0ae979d00ae8f8017be15d3a5745a003a7003a000000669d029740b6d77a68000aea87a6e8755b74036e82db5edb6d016d0500000db7402fad8b5e800ef0d9e8bc7c1d1d3d05e0574280002db780a4ba03aeada0005bce8e945e3807ae81d016d7402d7c00b58b6f005aeabe02baf400bed740002ba343a0000000
def x24 : List ℕ := [191, 127] ++ x27
def q24 : List (ℕ × ℕ) := [(191, 128), (127, 64), (73, 64), (31, 16), (13, 8)]
def h24 : ℕ := 0x1dab405f0536686e802cc96034cd0ead74000032680284b05d0325801d3a43766c8e07cceaba000ead158d8a87456c1a2b32c538649065494000325a660e86c1232204889b229a8068e97401d340756ba00000c8b306462c83538065960000016480b22d57c00052f802c6c354574685e6ed000024eb781aae815d17dbc029741dea00e96f3a00000d292405d06e99e0000ae816c3db5ba007400ba0dba15d0574002db7816ba05eae8005af816ba05e37450000b4bce83a000eade03a5b55f1f0e94eaba03a00005a015d7401b1d2d2f00ad9594e0f5d03abdd0b400f7800007476b1d50e8e97be00002ba743a179787bc074e80b685740eada02f3a0b68b781dd169e80b6d007e17ad5ae700fed03e5505a7401eba00e0fcb4a34bc02d39ef0f685a0b7855000001d2d5d001a1a577803de1ba1cd8e8d03a342be1540016db43aa006e940068b5740000374e80122533a169cadb53d57400f5f01d2d17bba00700065855add001d00dd0743a6cd05326800bdd3ab6ba001fabe7015d07ae9a029a0000003a2c16159412e136638016ba029a074f0f805036681d6e8015b3ab6800b6a874e8755ba02b7c0ed16d5000574e8296c14d6e800a5d017437401db6f0015400ea95da0eefe00aeb340003ac2d7c281db5d002da740075d016bab45a05b41d5bc015d16d16d0b7857400074b69680bc07c7474b4a03d7402805bc2dbc14017db43ab6801682d740b40500397405d07dd016d50e807685746803aa056bdef0b68050aae803b43b6807c2ba16b50b6a80b5a8f5cb7aa8b79c7400e87554bc005b543aa0003a074b5db5f0003d02a82f1d1d01d2f74dba02dae8057474b4000070f4a86dab006d6a856b687c5a02d2d81c3afc3340003668a0dd1d03d006d866e8a1696943672d2b96da14071cae87402db4140d8b1b20e83b6b40074b0ac740b1f1d00016ba00a594064d59a85a5e574003e3a28aca75453aa3652d1c5e75dd05e015d006cd85a746802fe1780b4eb87b45ae800756d02d015d14d05341a2ef0005341a7403f65e0acb414774d00754ae803a015ad55a0ad5eaba00ad6a8b57aba000b68b681d3aa1d700b4b682da0b4159d0ab400bd4bd42d0b40b6a058345ec74014ba16da2f0002d52d575e2d5703e2d31a6179d14b6851ce803f55342f0a15f05e0f68016a97800ae85340f4bd7806cd855a755d00eba005a3a5eb40019a068eb01b00e8f850694070050
def x23 : List ℕ := [6143, 3967] ++ x24
def q23 : List (ℕ × ℕ) := [(6143, 4096), (3967, 2048), (191, 128), (127, 64), (73, 64), (13, 8)]
def h23 : ℕ := 0xdb05d03a3a7415f06ab6f80ba159a3b6f7d7400003e0d2ba15d0756d03d5002be01dd774f4000000dd0b47c6e85742ba0d3fa0168b68a2d001dd02d016961a56e802b6ccd005a6819a0f6d0f97805a5aa2d5000755d0eadb5d02da1d3a000015d0f8e8eabb6de00002da2d5e5eb680015d0001d01d1d5745740b4f787ea0ee80000756be00b6bae8005b40b4b5405341d5b7800dd16d3743de0005ae8f85e75682d5500074af800beba0bcea8b55400f6ba02daa2d000b4d2fb78000bdf000003741b740add07e03e077474dd002be2d0003aaf9d2d000aed000074ed87402d2581d7c0756d16aba2f00015be15d7b4001da0d8b2d15d002d2f51d2f00ae872be15d0ef856e816f06f82f00bddd5740b5540003da02d7405ef401d3bd741edaa0f7a8bce85a2af5a007bd45a742d1569d00b68b42ab80005745ae802d1d5a15d15f002da16b96da01ce97801ea8f55d00b5c0e87ddd2803a5a00bddf01d5e2da3d015d0ea8b5540b4af695800003a77eb5ed02d5a1d0000053783b4b68b6f000074743a1a33401d2d7402b740ad8743f5b43d00703e774bc03e3a70029a0fbf7400bc742d1d2d3af5af80005e0f5df002fb56ba0007b56db4000ef805a7b4016d5ae80001b165740e16868e816da05a03f1dd5a140000e9dba03aa68695f140003a76df3aad8000174db0000b2abe2be01f19a06e97400acd16d768000faf168000eada03a576beaf8000074eb56ad7568002ba5a5b41dc15ba0e3ab56adb4000e968ead01d038b40dd06c00006dd016d3aa057401d503bc3a3e1dbbc02db680ae968a02d73a0003dec3a3aaf8074af816d0f7957adbc02803a00e95d0bc015d03e57685e03e38701d29695d17815d03a16af02d5055b4b5d0005eae800b4b4d0075402da5bc016969696a8ae8745ab682db4007b545aaef800074e81d1d07400bc00074a68e95d002d5a00074743ab4ba0ef1f5a0000e97401d740ee85743f05741f2ba15d001d1d0e3daeba01ba2801f1d0007b5d340374500003da2b65801d01680346dd02d6f86b6b05002e83acc755405aac7543a55b6d0050158e945743a774e80e8e8007cf6da003beaeba03a5e5a774280001d574000000787eba01dd2d0d9dedaa00005a74ef81d2f3fb4001796f056c2dbd7875b40001696ad00001ba71a6e80db34dd0006eba016ad3aa680fad7400002b355d003fae8e9ba0000e96ba03dae03a5b4bcbc00716979c74b785b4005ad4ab5d002801d0001f14b12c36e806e874eabe0000d740b5d16af000d1ba074b43ae80cd0050685d0340a02db681b62d5745bc000134574f96800eba074e803e5bc16d7402ba016de0b680382da168b403d7457403f5741d2da02b2d0bdd03a740003a574f405740fadaa00000
def x22 : List ℕ := [3301] ++ x24
def q22 : List (ℕ × ℕ) := [(3301, 2048), (191, 128), (73, 64), (31, 16)]
def h22 : ℕ := 0x58b153a7400d3a575d003ae829e56e82daae801d5ae80000b783c3b5d005ae80eaba5a5a001ea803ab6ba017874b5d02d1d3a074d9c074b56805a07474ae8074b78bceaba0002ba0bce97d00a2f2d50178e9eda005a00001d5f3a1695d0b6f015d00a000169697401d1ba0af82f2ba2da0003341df073a770002df5de001d501d0000d09614d5e034ae82ba0e968000d2ba037437457453681da28015d7c02bb78057c7474bc00e803b6ba002dae9d2fbcbc000068755d05b6da005f4d000002ba37429a6dd00074ae85b42de00002816d3a006eb800191b3405f00ace8d1ba1d57c002d34006dd0be852580eb74004d03b780eaba2d7003f5ba003aee07d6ad574017f7bd4d002f2f1d5e014d0eaf5002fa1d5b407b683801faf1ebe057c0ae8ae800014b00000add1e9a002d06c6486c07cd8565ac28ee9d03b4001fad743a0334a00e95d0ece0e8e969680bc03a0acd00acb001b21b145743b45aac5802ba07a55687d4169d0e874ccd86ce3da2ba002b162d53a703aa74e2b615d01a16ad70002fabc1eaf15f0beda0b78282ba50003b456ce801d5bc16d16d740006c6b4159687c29f1d05b6b00516a80754abd5d0e816b82baa29795de02da03874ea03f00ae9d03a745bc2d7ae8000f78b5c1ed7c00e96d0ae85e0016db40001b161d0d98d715960a6800b596015d074b5407b45e1a3a28ae838002d53ee3226f41d153a74077468016b50aeb81929a9d2b85e53415cb56b803742b805742f2f0e9c74a01d2af7b5416ad514280028b6874eaeaba00eab7415d00000563640c9b30a4ea9d0050590bd832b5402ad2bd6c7656c2807debe05bc16db68ea800001d574382dbc0b6ba00b6ba0ae850001ebe16d7c001c700058ccd0cd02d83343ab6ba15d000001a534003aa569a80da00a1d2b60d8cb4e3a1d002b0aeaa06e8757d001d05b602be7c016baa00b39d3e3dab56803a5000a00cd059ba0068ddb5d0001b740dd0000
def x21 : List ℕ := [8191, 1663] ++ x24
def q21 : List (ℕ × ℕ) := [(8191, 4096), (1663, 1024), (191, 128), (127, 64), (73, 64), (31, 16)]
def h21 : ℕ := 0x15ab0e9d031d0dd0cd01d5b40756f7df000014d00b5b1592c15b74000db0169ad9a0056e85745745742da0015d1edb402d740b796aa8005e0002d754db680007bdd5b6828071cba0b5d03f57400b6da00fba07b6f5b4000ae8505ae81ba0b6d0b56f03bf680003eaf95d0000e02ba5ea2d0002b6e816da1d5af80002680b589619e003eb6ba01d3af6d005b782d75001db50a6cb43a7457c3db6ba00000755b05a6d581b5a2d5a57002f76802b2f29d02ba1d78ae995d141ba296a8b540edb4073801d386e81b1d00e8ef875400fcaeaf7401c00074f581d15b0d9b50566d45655e3a2f002ba1d500a4e98c1d332b3aa1d0a0756f0158ea945343a1d0b68365a1b2852a5553abaa16a8b400dd0e1da1c5b4017b9d0741b015f6e802ba0b5415d00bc00aeada02fb5d0016f002b50b5e0585ae802ba5ae8002d3ab6805bff002f51dd31d3a2874af805b6d00e83a0575e8515d0bc0015d0f6a82da0754e15d006d8552dae80b4e9d0000b58b6dfe80017df78002d52d2d77802f05b4039d7400ae85b4005a5773ab6d00b6dae80003a5a6dd03b4002b6056c00e96be0155d2d00e87074680ecc6b5866aaa29f96bde02f05e0755b02ba1d3a5016aba07578b57d05a0003a01911562b33a07ae801a5e0ef8b5d02f2d5001d687bc3ab6802d3ad1402d0e9f02ba740e8f6ad057402dab414d02d001d3a179f016d16ad05b4700d99b06abc3b561b0ea55aaa2d73a29c516994a75542802d73a1d3a0074e82d5742d05742d70017875415d05aa0fd6da02f2f03e5e0002f57c5e7400e8e8e9c705f403a5a2d574000158cebdb402db780074b4dba06e800074b5d00aae8e802de1960002ba2d740012313aafc0e9bd15d2074875980bc16c3ae807dd057d5d0015be06dd05b5d070000d8a9a41c06e86ea9b4003b401f21ad14ae99852ae8aa02e83ed00575781d7add00bdc03755d00756de05f6aa80002badd00ae95d1796805a75c00005258297416d76d003605b78002e802c5a5a2d05b6d0006ca6ca0ead7403ab681695d05747aa00068ae874a1d00565e7405a75aa000b683bc15d5a581d2f2f0000b46806d9a0356de00000374156979d0583a0cd069be00006ca4b443a1d036687af80075f00dd019160e86e806868aaa5d0057413c6f800cb057c0e9c05ae803eb7817ab806d4687681dd3a03a00e8add05a0e802be0b43a34b6b2c7400b78005b780a0b4f95f0032c16bc00bc2d2d5a5a01405631f52f16801f7b40b4af83a0add03a2baa0036b47aa143a00694e83636705aadd03a0701a12c0d3e003341d57402b347eba1d000007c01b1b50d866cd46c6abc1e9b2b074e02d1d16a8e80e9c0ae8f42f036280daad0747439d2aa802d67ce805a0f8b05741d168f80dd007cbc4a7ae802d02d51dd1ed7400af8ea81f02db4140b78b417834b40e8dd0006cc598a2d3ad57402f02d61554014a8563a168b5554bd4b6d142d0500362c1960bcbd400ca8cea86c6b455b782f01685b4ea80b4cd0002db20058b1a6f83a755d0003e74ee82db78740566800006d9b074eb5400b71d2d3da28280ba07687c00746d80cbb07c5a503d00
def x20 : List ℕ := [131071, 16381] ++ x21
def q20 : List (ℕ × ℕ) := [(131071, 65536), (16381, 8192), (1663, 1024), (191, 128), (127, 64), (73, 64), (31, 16)]
def h20 : ℕ := 0x1489b311507681ba1ba01f06cc559d5158615b14cd8c987436f45b405743a07405246c32c0566d4acaae806cab685000e9d36d805b41b15d0f8003a7c76cd806d4ead2c05ad8005a3aae82b74005755d05745e3801f0bcbeda002ff6d000756fb5d00015f000f7968397ba800754eb839615d00f5d077416d06548566cc05663a550b46e81fbab680017bde001fa80b6f3a77c002f2f7007b4565aa1dd07c07f43a51405ebc0ad54ced5785a3856ac2f17aba15d00e82ba16d603a3e50178057416f07b4f81d5b415ba0b55d0017de003ab682b7416af002ba05ae978005ae8002ba16f01df07b682da0002d740b45eb5d002d5b40bc02d2d5005bc1680fce9d2ba00a1dd01d2ba0056c2d5a05ab43d7401b19d28a4d98742d1d1ceaba0af82ba000bc5aae1f005655aa71dd0bc5a0e8e9c5a280169d1c77c0b545a3ee2d29b5015d0a2b2d05bebe001683f2d0703a2db4001dd3a17aba02da005bc074b45000eab6a0bce8f5fbc00bd7af03aa02dae8075b42d5a01400ad9a02be5741f38740074d02f2f7ae800b4bc7c03a2fbc02ba0ea8b68b7800000db057437c00f8b6d02ba16df4005a1d2d141fba00005226cccc1b113aaaaa0add00e9d3a2b20f803674562dbc0dba005755b50056dd002d34002ba1d0ae8b780af805665e550acb47a1a741d5740015d053407585f68015d14246ad42d143aaa5b6803d500a29a015d3b81d15d0e0005b6d3e017816f0036666436615d02ba056e877c3ee000b554c991853a159b53a0b680f87c57543e07456b43a2960e8b5c5a2ce77c001697805742f0d8b4eada01d7000e81b73af36064c835665aa28aca75ca0574550e800e9d074bc2ba6e8001d2800b55558c958258f801b7403a01232300add0ae856cb40b55d00e9d4d001d3a001687685ee01916b778005a7402ccad816bc01d5740755d016b0d9b3282b6516adbc0b6fa003a3801d5e2ba1401a6e80743a2d16d5b403ab41416ad741d00016bd6e80074e9d00d1f16bdea05742d7c00029366186e87756800b4ae8740e868f80729a01d1d2f283da75c050365a0b7d74015d2819a5000f8ee01ba1fd740032c30eaa9d475474af8143a5a28aa0bdcb68b416d00574001f0b1d5741f5ab5c0000e8e8e82ba2de0e802d55ab6f005a03a178743a01d2819a07475d02de0015f07c374574001ba2f001b0eada074edae8001d5668005fc766801d0074e96f00b43a74701ba1c1eab7407c7401f000645e9983741de9891291683aad81d0f5850db0dba00dd0bddd0002d1f03bc53457c002d3a7405747aeaf05aaa007c7c285e5e77c3ba01d5b40e9d02d394e8001d2f1d5b40e9f0001682d3a1d1d0ae8000743742ba1d5740178e95d5e0b55400af85a5bcb780017bde05e0bdedaf40000eadb68000036741d3873a3a0b18b0ae85ae801ba15d0a01d19d0aea80eada03e7c0d98d98aa56f457414ac6caa1d74028bc5a0b68ae82968acc57405e15d005af800b681d5b6805eb416801d2db40e9d1d7b5f00000feba02db6ba0002ba2f3da016de00b7800e8e8ed6f142f02d7cb400e9c00d8e8e8f5d07a07f6d00a0ae83a2d05003ac2b3656ede000e9be03b5d001d2ba1d574003a7c5b45a74f800b5d01d50bd685756d02da1c0015d0b6d05ae814d0e9de00e9d742d5ae8000be8b405ef5d00f543a00a68756816f178b4000ae85aaa38e5f4003f781d7400064d03742b7407787ef80ae85bc5e74a01d5a14000159a0566802d2ba07aae95d00001d740a2ba29a1b53a3a0eaba0003aa74e3d01d28000
def x19 : List ℕ := [149503] ++ x20
def q19 : List (ℕ × ℕ) := [(149503, 131072), (131071, 65536), (16381, 8192), (1663, 1024), (191, 128), (127, 64), (31, 16)]
def h19 : ℕ := 0xb4cc6ad4c6cddc5ab578074dd015ba01d0367ab6817af07cb5696d15d0000b4eaba00eb8b5f00003a5bc0b55d0daf016be028f68bd595474340056e815d0e95d0e01ea8e9ba07a0eea8f548cac62a1680b68b5c15d02da06c6aa505bc280b54fc5b6ade0016b0e85a66651b37a16de00b4aad8ae81dd005169a016d01c2a807556ba3ba2d50001d703ba1a02d3a16da0ae800e8e86e80b685515d0e00ae83a6c5156c366cc178a179aa02dbc003aaa6565661d1457d40aeaba001d5a179d682d39e802d1f1f1f2802dbc01f2daed000e8007569d3e000b787540d9956d01d1d0b6be16a803d743e0b68b5d00f7800b4b682db405e5e1680feba02da00b68005741b740ebdbc00140dba06e85743aa002b160f86e9142b2b131b330e8034f83d3da2f05a742de0e96f01e8006e83a3d7c03a764326cc06d5876f5400747c159554f54741d0e03ba1c02d7415d16ba0ae86e81d0005b42ba1f574f7838005b5f001d0b6da003a05ae874ecba00b68003a179c16dee800bea800563333a550e8754a6ab4ae2d02d332b362a86cd5982ab9dabd156957874742f05ebc02de05159a9683b57a3bd2af1695d016f01795d0056555b42f00b6d016fbc0156a94eaf0aa0f402db6802fa1f05742d77801781c5ea3b2aaaa9df85a741da15cf9eba2ba0b6a8000aaaeb8a5bc16ba06e82ba075d50000abe8a5f5a80b6b505a7402de3aba07b780bd781eba02ab015d02f015f02b7405b403fb4074b685003f7803f7805ea7474bc1c1d0b5d015d50bd5d0016f3a0e94070740b5d001eade16ad05a2d02f15de2f003a5a02d5e00f57ba00b45a16ad14b568740b6d03a9f015da05574bc016d0b781ef0e8179d3a000574002d2ba0f81b5a0ae87c2f3a0b786d4e74ae815d0bc0074eae8574002d7754002d2ba1781d5a05bc3aa77b4505b47b55d0001d2ad2d3828741c006d4a6c74385b5d001d333362162b515545aaa644466e6cd42b5329305a1d00b4f5683d5a57c2d74005e0016945e37416a87ab78a2afabc016f0e2f503a55056ad543ac0aae654aa6d47a741d15d02d3aba5a00178a2d3f703d7428a00ae83e3a6f801d5740f45eb6ba00e9680ee8000
def x18 : List ℕ := [4194271, 524287, 253951] ++ x19
def q18 : List (ℕ × ℕ) := [(4194271, 2097152), (524287, 262144), (253951, 131072), (149503, 131072), (16381, 8192), (1663, 1024), (191, 128), (127, 64)]
def h18 : ℕ := 0xb5898acda982baa662d35aaa01699314cca548252e416999b3055514990ac5576ac356aa1595598a2d0e80b44e856a2aabb562b50cacceaa83b2ab5155954168b43a0acd8b42d5a0b43a2b33556615558d54563aa1d57402f17b81eaad1d01ddfdf680382fa0a007d6d02d2d742d0168074f45ab5d02d1d002d7416ba02d3ad01f2bb403aba178ba000e95de0155d0007b682d3a05b43a3abc28381ed00ad558a6467dc0a44c6ac5aa2a9329b1b28b78001b32d0e85650db956945b40d8d4bc005b682d056e82d05ae2b3333761d3550743aaa53a07a742d6615d02be016b10b6ba001d5315d0ae9c56432a8eaaa94507b7805ae805e0a07c3fbc001d76e800565aa1d0e8743a17d7c00b783a3a503a07680291111955555d8ae80f6f001b333331a95f02da03d740073b42de0a745bc07c2f2f7056e8168e05b47ae980574c5a6f6d0280e9ad740a2d5e15eb2d501dc01ede0b68b57805afc07b782da2d500bded02db6f0002f7b40b6f003ab696802da2803abf81f5be801f96f16be005aa280a44a6cccccca2f02de03d53294d01796da02df6805602da07681c28f6d0074b568ead562f0000575d0015da000e83a1680d999aab50745a5716979d05641b31596a87c3f0aead0001d38056555552386ccca73839b19554bc2b740b4056456ac0cab1dad500eade00eade0ae8b5ef000bcf6de000bdede000ead740002b7650f83663ab2d50f85b68077801ca4d9872df6f0000e3bd29bd14eada0a1d1598aed681e815d285bc38755d000d9884d5986c2395994522553352d5316b8c52762a80e9968566ee5e74003a53ba05740fd783e07b403d6c178ae85ab402f5ea05a742de1d5d3802f00bce3abc0f4f7816d17b85a2da000e8b45a07c7b4145a0015994d555594a179d477532233333361b330cd888d5555686c4a6286ccd9540b681b2aad3a28bc16bd03aa5a740562e6c33329b2a98b47e2d71d5a2f00745743a1ad168a5a0ea850a445c88373639995d995547a50d94326520e945a3a03b1ab075542bab6d000aeadb400b40148a94d5995d453db402b740ae85a02d74002b2b158a71b351968b45a02d2d71dd006d68ac0ea83aa5ae2fb6d505f400a0f5d282db403fb400beda00b45e05a0b568b43d5e06f8b68ae83aa2d55000169e8b4002b2a96aa94b783a505a0b45bc02b2a9c0
def x17 : List ℕ := [3061, 1531, 383, 103] ++ x27
def q17 : List (ℕ × ℕ) := [(3061, 2048), (103, 64), (73, 64), (31, 16)]
def h17 : ℕ := 0x774c4db980d3343ab5d0000e920a27686f8287446a87444ab143a2b62d3a63e00ebbaeaba00000e9ba1d3a574000adabe0056c3a2da0d0c88d87c0d2aa9ba0e80dda017400a68056b404920236c36ae874050eba00d95b6074146c6dd056f80add005ae83e7ae80003aa5743a1d02f70380adab00ba07d6af505b7800be2fb5d5b402d500036bccd05e07aad81b2d282dbc02de001ba51c2d2ba1c3662f2fb40517ba03aae80e0ae85b41f3874a02d2b62ba02db7800ee83a1d2f056e8007b78002bbc14e9c75c0145ae8e968a01d15d2800eab63e5005ac1f2b60d869780056e85747e1405a57402f629468743742ba5a5003bf07e74b680e85b5d0015d1d6f05a6bc1b1b306ccae83a281d6f0b6d0005747bc074742d7a0e81e82d168e1d280b4e87cb6802ba00ae870aeabe002bd1d3e05abc52d16ad3a00169d16d1681c3a5056d800af8b5c074740a1d2d168755ba00bcb545ae2d716da007aa28001d5e2faebb5d00000f803ebc3475d001db7805500058e8d374006e86cd01fd75ba0016baa0700e9db402b743aaf8ee9ef01c00778000acd02d7403741d5aeaba000003472e86eabb4000aea974056dd0014ba06e83ef8075d03aae8755d2de0000016c1d6dd000ef06d5d15d0057d7ad74178015bbc03ab6ba005f6d0ae807ae9c01c005756ba005ab5ba02be1d5ebc0017bdb5d002da0ed0b5d02f5ae0003ab7deb687000ebc01d5bc1efb7f05bc5660001c001d740755d0ea815d179d57401d000eab7405b7817b8b5540a2dbc2f1d015d0f85741b1b1d02d5a05742803d2ba0003aab474f81f1d302ba16ba000ae8f5d002d755d00bc15d17aba17801d1d385a03a55745a16aba28001d1eba056e85a72d000000dba0acb37403ae5d02c015d756db4000002d3402cf8ad96e80035ebaa5f03b43b6de0000001ba1edb400db7405b4ba00b6be1d5745742f2d5000035f02ba3e5e0a0b5d01f2f075001cb340b6d03a01f75eba001c00768a6dae8003b7daf802db4515d1405aae8a2ba2a8755400aa03756af50075470db06581d2f0b5d005b6d015d00074b680d8581f1d5740f680bc02f7416deb400e74b4b5403aae8005ae802d7c1d00002b745755ba0002ca5b012681d6e8b40014b66801d740b5d0b5d1d0002d342f0574001b1d5345745ae8007ddf0f687740002583b4d00f86945e01d2d7402dbc1d2d005747400179ed02d3a574b6d01c02874a0b6dae8015d2d3e700ae9df0000e8ed0af96d145bc01d2d178007cb4ae80005eeba007be81c00159d31eb0d9d503a1d2d2ba015f5adf006f82f5ae803e000bd4eb54ae9ba00cd016ba16d000503a003aaae833400d942cd4648d029d03a7add0001ba15db6801d29d51a5e1400074cab00f0890910c3236619b32dac0e87414014d7c0b6d16800e9fa86e83e5000dba0a5b06ea80b5ba0755d07474b4000ae8e968000dd5a74006803244419566604899d1a39b80644d5d2c03a1d14e81da9a9b2b0c8d6940eada01d5a0743ae056c3a1d14e8ecaf45a5a28ab45ae80005779d28014ba0dd00b6ad001d325807431d17a9391698d9b140523a60cab0c6ccea8a2d62ab1d50f81f0b5dd1dd00b781d3a1796f5b78000e9c16d5015d0f6da00e000755f1eba057c5bc001b3b740ead740015d0fbf3a3a0006e83e3a7a5bc5002da282faf80a001d5ebcb685016f57401f2de077473a5a5eb78002da016da007755d2d002daae9d05abd78005ab5d03ab78016aad5a574016943de00f401696d00003aae8bcb5d01ba0003ab56d0e0b6956ade0b4029a15f03a5e00e9f0001596abe07c0f5d02dae80a01796f1de802f06e8168e85b4d42b2d514ea81d339d05a75b45285a3de03ad007a516ba02d38b7801eaf0f402d38fd47741d02af07bd78514e9d002ba2b76de0001f281d3a0179eb2e8000036c1d3be015da1d5674001b39d55b5f0add016f00003d5beba000eba05ad9a003340e8e978069eba01ef0eade5aa000bc3e000574f4ae87c37402ba0e87c7bc5b7bbe00e8756d00e016ba141c001d2ba5740ead0a00e868755ebe050f40000786e95f0074bd5d0002ba16f0b403b407569f815d02da003a00adb025ceaadf6d000006ca683ea1d3a0000cb05742ba0d5b5d7c0000159a0a683e2e8000d1d1f0b5d05000
def x16 : List ℕ := [12241, 8191, 6143, 6121] ++ x17
def q16 : List (ℕ × ℕ) := [(12241, 8192), (8191, 4096), (6143, 4096), (103, 64), (73, 64), (31, 16)]
def h16 : ℕ := 0x68c93a05ab55bb400048d0eabd74ed17d7400002d2bb403e3add005add0056f85b57803db681d5e500b40000dd07559d003ae80eb3400eaba1f3d00af8b68b5b006c6c280b7b82f00364b015f0fabe2ba5bc057c2ba16ba03a3ab6af005b4f8169d0000003a74d96b803ab781ed3a740000db3403747a0bd6ba2ba0745bc2d002daf8141e9cd0ae8000b6be15d0b5d01d2f70003656e0056f874ebf7c0003fdd0056e8aeaba0016803ab6f05abead074bf82f02ba15d015d7402ba0a000551db653433403a0019050d95d07474e8a74e80ae80e8e874b5b1d0003740bdefe01c2ba005b4036575680eba02f16d050036c3b62c0536a36c2d34016f14d0ea8014d03aae80029a2f6e800001b3e15b34036e806e85adba002d75c05d07695f003ab787457682be5b403a7ae805b45a756ba1f38000f6ba002f000bdd07cb6f0003ab78179f805eee00b6d74001ba00000ea95d1dd740b400d9ddb78006583346ca5d02de3de015d0eada00f685754d0077c02ba02f00003a3a5e1d2d7405745e500b4e85000dd0b5d05745741f0eada0ae803aadb81eba02fa3d5ab405ab5d0000007402da7416db7803742d7400037403a5742de16f00002b2680adf016da74b6f5a5b4070003deb40a057579d574007aead6d80007af8159a015d02ba015d0b5d02d75d417d74beda000b5d074b68380bdd38002f2d2f7bc05eb416ad0038aed03a0ed0ea1d1d1785b42d516da01d000005341d37415d0755d016ba0bcae85b780e800e96ada016b80001d574005ae8b54faba00003be768af9f000e9b6e80add0e9d5bc000536d006da0bdf0ae9eba003a0016d3a3a2da3d0006e857681eba05ebc0b5c3802ba17ada00b4003fd6b74007eb5d05eae8af85b78b6d00005b682f7000da9d2ba074a1d1d70a07efe82ba17805b6d01578503742d3be0af87dc2d74f6801d074bc001d5743aa05b45e02dae1ed03e571c5741d2d0006ccb6f05ae807d6ba0755d16bdb5d6dee000000adf057780ae8af8ae85a5eb6d0757be00fdd02800b796d16802d0006e82f2fe3f755f00680bcb4a6801ed745aae80005ef87dc0bed03aa0003a3a0d8e96f01ed3a03a75b457400756ba016f0e1e874ae8003d7415f057c3afc05ef6d007547ea03af780e956fea0281d3f01c05bc3f717db6801fdb6da005a0ae8757d00b78a005e774bed0007b6802dee8056e800ae80017bdae8b5d5a168e01403a3a77c3a6e801d00005aadd00756ba001d2de1d3d5003a2ba2d50740066803b69a0000eada01d07c0b6805755f007ded740b5785aae81f7a01695d5b400f6be003800bc5e74b780f5d07b7b83805e74b6f003d7c0e9ce805b6816d50500b4d1d0075cd0e9f005b42d1d37401ceaf03eae81edbc02d3eb7aba00000b68b5d015d0ae87bce016af1c0ef8bed7400b780b54e95d02f00ee9696ba074bc05a00fdda003a5a075f072f168e01f2ba0b7df42da1d0000a05e5e5ab6ba0002ba2ba1c2db405e00e9c0ead168007179d2de03d741eba0701d1da15d003d00bded7400f5f07ee0b785f69c0287b5d0074b4a000756da7c0073a07475d02d6c2fa000b5d02f3a57400e80e95d00a0fc05eeaba01d1f0743a5b687b42ba03ab42ba70005f4d0074b400e97807c00ae874747401d3dae874e8f8e80005eae800f5d400d96da02dabc005ab56ad5b4f9f0001d5e0168bc75cf45a74dd00169ba01400
def x15 : List ℕ := [6121, 3967] ++ x17
def q15 : List (ℕ × ℕ) := [(6121, 4096), (3967, 2048), (103, 64), (73, 64)]
def h15 : ℕ := 0xcad024c64ae090d2b634000b23da0755f0057e9a056680cd074bdc000cb0746cb015d06e8e8b400576babdd0000e07c00ba57c02da00b1ba003741ae805a0b5d7bc680000659b75be0003659a0056eab6680ead7401db3400db00000b59a0001f1740e0178db02cb46d54d1c16d700052481264c9802db5f00076856c5343a2b24068e8e96b34000069dd7ae800000c858a75fb076f803da1d51d2ba0a1d00b7ada1d140505a6815f074503aa06681d2f702dae85742ba5a0747400001d33405742d07ae8056d80e8d00e9eb7401c0057474668015d07474bce96ba016d7405b782ba2d00b787540501e8002d836c3aa74f87c00ad4e8d0b68515ba07179d003a3a29ba0a01f2ba16dadd00b6d000e8e8a01baa006c5743b5d000743da0755d01d2a8a2de1d3ae8280e9d145747400e9c0024658ee14d0cd016876f0005d1d5ae8002baa002b0b065803b4090d0ea9ba2bae815d5bc000002d4a5d0a0742e812c032cd80dd015d5e0aeada0036757c5b6a800e94e8dd02ba5b680006e82de2f285ae95d0a000bc74b4ae805aa07c7474ed000b6d05b4005bc2de01d1f0c958566b5540b785002ba5a0006cb43b43875d03ae805a7542d2ba02d73e02f014178e9d15ba02f5740eaf5ae80001f3aa585756d000b785ee003aaf8eabe02f002dae806683aaf80ae85ae815d007c74b6d007b6f00000b0d5ae800ae85743aa0ae8754287016ba01a6cd0000b4743d743e5bc014168e85ab05ac05a75b42d615bd015b0ad68d0000f78ae81faf5e05742be05a5eb6da003e5e5a00a0ae857c0f581d0ef8a745bc0b7801d0ae851dd0a002d5b695d0003d22d61956036ace2f7b42d000eada050eada050ead02ba39e8b45a51e800f58ae803a5b40b785342da2d016d0b6d00502f3ab780b54e800001b21d0b5b600dd006ceaeb057c03e74b6ba0005664aa19328d8e81d0e80e9dd028ae83a0029a29a0538d1ba1d500b5403a5740016be01a000e868e9fb740ef85700eba001dba0ae8534285742800ae9d57c00a05346cd00b5d0002c3e1a1d1d5bc005743ab40b5d43742ba802ba2ba740ebaba3daf800077d5f00bd5d07aa0add07afbdef42da1c000ae8b5d01d2da000ed0acd0b6d740017bdbc1c1d002ba1d2d02874e0b5d0696817800032c0074668ae82be3fef8001f2d5745b6a82da2d007ae00e9f0b585a7ae8017f75742ba0016ad62b1b503d551dcf9f0001d2fa7402baae816ba0005b6874015ba05ae81ea9d2da0b54003a703aad99406a8321b38f4d5740077403a341d01d0574390f47407032ac1d0cd00ad68b56aba001a15859456e815d00ae82d747c0016be179ba000ae97b5aa00705803dd00034ed014d286cd006e816de1d3b78003ad2d1d02d000
def x14 : List ℕ := [8191, 3967, 823, 383, 103] ++ x27
def q14 : List (ℕ × ℕ) := [(8191, 4096), (3967, 2048), (823, 512), (383, 256), (73, 64)]
def h14 : ℕ := 0x9621944aba28162b46d45eb55d00374005d0cb3a1c03ae82ba5ae9d01d3a003a0005ba002e8aeaba007742d57c03aad81d77403aee81b5a1b29d29a0756f00003256191992940c94942d502b1594e81ea83655005a77416adb68016da00b4eba00b782bb416d1402d740b68b405e003aaf8757803874f8bc6c05e0bc0e9962ba06d4d002da29a1d5b7800eaba05742be00056583569aae87c754000019119330d9ab5503636a1b2ad2c03a68036e80003666a36b42ab86d5a8a75a3341cd01e97d7403a0b6da00b68755d05743aa01df15ba0196002f5b4145bc3a0e8002d6c5074ae0756be005e387cae87568168007c2ba00365a1ba05a73db4e805b7f740001d5b40b6874017d74074740037400d95cad85e2d57405ab545a56c31b55a3a38283a7c00b4b4195618a016d0b45b68b40143ab5d0f6f1683d500000e96f02de16f0e9ebb402f70074f6d7400bca0b6ba0bcb4aa01c0a05add005e7b78e95d1d5e00005ae800eababc16d17aba16d00005bc00e978f682f2d0574285b42de05a00b4aeaba005b43ba5a5169403a341f0695d0b78b55d1dd00001eaba0e95f003a7ae80f5d077c16d16803ab6816d1681d003d341dd0a1402daa1d55a529d7405740b6a800754280747c15d57405742bae82d741d1d28005ae941c5740016aba2d3a03aae8000bc74b5da00016f2f02da05e000df756b740000b6f3ab5d3d000016fbebe0e80e96a8b540036c0056e817db7a82de0b5c003a1edb7805743da1c0000756d7400ae85743806db01dd1eba0754007474e83a15d00074ab46ca1b2c074cd8f98dd00e000df00e8ad583741eba0ae82ba2d7aab5872d0001dd0e85ae805a5bc0745a29b1a940e82b7541d5550168e8724075aab400e97ad005263e0ea8abde815ab0ad569f00f8ea80e905240d1464a3a1dd6d03a0074740a2ba0f6b01436b43a14d94c3e0a01b6a0e99a2be002cb01f91cb180d898d954a1b28e9d16d16daa00320e01b331b1b943a160e8557eb01ede6cf4007beba005b682d015d57402ba179d07402ba16aa8a03631d52da28ee1d2be051403652d2ac0aebaba003ba5a0f6f000e95d0bc16b801d3a3da2db400acb42d1a0680b40c98029a2be0add03856e81c2d017ba038f5f5ae800b68a02d74006fab340a683a0001d516ad5a029a2ba05a03dae82b3401e9a1d500ad8ace9ba003aa0e95d03a07668050da958b6d7405e0143a3aaeba000f6828e6983e5a01d02fa00756b019158d681ea83aa505b78050
def x13 : List ℕ := [1048447, 524287, 131071] ++ x14
def q13 : List (ℕ × ℕ) := [(1048447, 524288), (524287, 262144), (131071, 65536), (3967, 2048), (823, 512), (383, 256), (73, 64)]
def h13 : ℕ := 0xe8d54ae8b02ad3403740366c581cdb03a3b1d516f0fbdf7800add03747b56d0001f5b7a805ae82ba141ed1e80068ae85503a1be038a6800d9d70ae81d0da96b8add03ab5d590f8755b001dd57c002d74e80b55d16d05ae5005eb78af82ba1d5ef94015d169f0005e7c1d5ee96801d3a016aaad1402ba63d7c02b3aa14e9cee96b80741c5e2be000dd1a02ba2f3a01ef005e0acd01d0b37400ae81ab5d0001ba1ed3ab5800aeabe03ad605ac565a5036a5a73a02d38e80016d0eaba0ae875402ba0ea8b5dc15d16a85a74740f68a0a05ad8a0ea8d8bc143a5a1415d0b5c5503ae81d3dae802ba50e800b4178e800d9cb057406ccae80e9d0e558a56c3336450f82d3ab6800b69d02ba3d0b5f01dd2d00f801faba2ba016aab80f9e85641ba070074f802ba15d017da7405b5c1d3a2da05a5a3b403a3a6e85b400055ae5e000756d02d16d00b6ba002ba0eabaae80e8b400f6de0000f8dd3a016ba2ba0015b0ae82d3a7403655aa0b28ea98d9d283e28bfd007c02d2b2852c531d05a005b42d17ba55005a755ac53bada16d05a03ab5d00562b0e85f403a3222d5500b16d1680077005ef41a3af807069c2da001d2bba0ee82d1b386e856ee8d0c0d000dd0af8179d0fc03742ba05ee5b43a0006f80745266acc70e9b602b2d50f8ae82f2d5b6d0003aa0bcead63a7428000ae8ae85e7578b683aa005e00e8e87b6ba2815d002f7e0ea8507ae875dd00015b95d057457c16ada5532ac56b40ae80ead005a000b4e8bc29297ada01d5bc02b60e8eae7b45bc03d55552ba03232aa8eb5857c0075554b5473a574000747ce1d380afbd7401d5740dd17815f1dc0a687b5d0001694e83aae81c1d3a1696956d74000e9402d5eb417ad16805f47ae003beb6affc14000746a2ce806ce2c680536c29b5a015ad21a8ad57b14f805eff80526c42d61d0cb4d4b07450b4e94140e99599d1a2851489b06c60ae81d595785a2a807e0b6ba016ba03a0074a5aaa3621b286c6653a571ce82b2828740e874a2d61b36a0574178a7578036f41d2ada028bc3a5a000e9ba602dee16b803a6d80b6d6680057405b682da00bef02de000
def x12 : List ℕ := [127, 61] ++ x28
def q12 : List (ℕ × ℕ) := [(127, 64), (61, 32), (37, 32), (13, 8)]
def h12 : ℕ := 0x1626c12ac02c68199360d9d05343a56d99a002d7c343aaeaf074e8bde8005b474e82da2d7401d2f57403807747742f000e8e8b687b6ba0001d557477803e03df780e9c17af00e00093405d3743ab780006f9681d07c006e80001224366c03e0ba0684b0649a05adf15d3a00003258664d0334dd00f9d57416f15d17a800006cb57c00f9695d15d001dbe02bab6ba02d700003a5742874a57c1d05b41efe015d74016dab400e807bc15d0002b3ae81d5741eaaba001ebe02b7405ae80ae8b7800e956d74df000016ba5755d0000ad801d2ada680000d1aaf8f685a3400b685a700ae81c002e853400049449834580492014c9514ae8d0dd0d9da000baae800659d013404b16f178cb0b696580cd5740015be15d574003af5b74001d3eb6f003b74074f8f9dd2d000e9ede01f001d3740b4cd06681d2de000b474a2d7c002bab6f0015f03dbc03a0007c7474074b5d002de1782d50000756b343ab5d0eaf740007ae87568037416f02da00002ba06e83e1f2d005ae80e80001df3aac86c746d874e9d000ab7800002b22c145b534006e99602c04d3e02961db60af81d3b5f0068af8b5d574007b5d016ba02de1d740746cb45a74e8000000074d0d3aae9e00005340d93401341fae803a74e002d9a016ba2f02ba2f00ae9a015d0ea8b7be57c00000e8e9d3aaf8016ba05341d2d74007003a707cb780e01ba1d56e9ba05af83b7401f00000001cba6492c00d9606869d5bc006f8af85a25800019a06f83340a000091a6582ba01fd740acd0acd16d74001d1f2db401d01d1d00000b2d0b30d01a5a01f28d97401adf00a0d9a0566805e1d38001f1a16e807800334bc0cd000d95cf8e9d056f81d5000163a6e819a2be002ce87d6bb58567d4d0002c740bc15d53f5a00b1ba005850dd00064b0516f03a741d2dae9b74001d258e96f0000b1f3ab5d0003743a5f6d03a50002d740015f2f2f500075badd537400001c1a742d6c7ca6800cd00501dd74e8740535d3400ae8e80694003c824d002cd005b2d03abb6959d5074b780002d7401d007eba0515d0076f037c0074f01d2da1a0b5f003a5a31ba005006e80d02da169d0e0740e803d6e82bb41ba016f5ae800006cd1469d3ab5d00005b3a6cb4000ba0d9d02f02c0768005a4b05e06ce9d5ae801d5345aa003a3a2a80192c0e9a00aed6780000724319553414920343e0668024f8b0155d37401856ae83a3aaa0074ce81d574001d56122d4dd0e8d3af800009a700697b7407c2c6df001960037c01d7b4ba002c6e8a5f06dd05eead740003a680b680000249600cd1d3d01d02d740a074d754006d5f00007000b0b0682c2c9340002d812cdd00296192c0ada9246402b27605acc28b3365a2ba0740b40f5f006c74057c2ba000015b1609124815d2074865598028049066c754b602ba028565ae81d3a75405ae802b7414f8d9f81b32d3a03653740af83a1d2da01a77003a3a0178a057453a7406c0d0d00b4005244eeb07705aae074c2c1b60c9d50575c56b5786583ab780003e2e876d740000696f756baa00014000b3c03a0dd74000334960016c3a742681a56e814013c1d5b5d0000074d029ae800d0281345f4ba000cb7c00ba0dda074f85a77003ae9d016da0505bc00374e9d5ae80006f85742bab403fb4001d0000dd0ad901690049203ee79d2d0007b5ba07401add00af814024b018b6c0fdd0b68e01b1d1d03a741d1d28ae803a3a1a36e874a680e9e874b4000145a36e80a00f6ba01ba2f02f1b0ed5d0ba15d1d500140eeabea02a8015f1de00036c0e9d074e6ca06c7403741d16ba0015d74032c3e015de00001b6a15d2d7c03aaed6e85742de2f5e38074e96f2d5003a5b5416ba05ee01c0000056681d2db01b7c1c756aaf5b416baa002baa2f55756f05740b4b5c5ae28005a00000e9693475a6587c074340bc000b5f736d000324b002e836c74e01b63a70363e3a5e5b45007c7140012c1b2d1d02f2d77807745b45a001b74074e0f5d016ba5a005e57c1681681d395d02801b3a3e3a0f40ae857c003d7405bf80bcae828b40001920d4c74685a0e95dd0e81b2d0e8e0d8e80b4e81d0b5414d0bce8074a382ca553a334bd6800029740496069d574001dbe974003a535d0076db40140dd5ebebaa0a003ae80beba0a000005a55e5a58002c3ac075568ab132ba14680c1a8b69b0500c89991135601221232d818a7496000244cae98a6e03c1db740324960036580ebaaeaba5eb400001d757dae80001ba2d740ae83e000164d00eba0e9efb6f2d50001402d347c0bca06e85e505002ccf0eabe0d2800cd0d029a0501add00a06e9d0c18d740126c42baa0a5275542b35abed00bef00add0015ad5b6d005b5f0003aaaf82d74a00075d0280b61ba575d00003b6ba005a6857400500744eeb03b47ae874014b600a59a05a01d05657d5d0ad86d680037c19a15d075f9ba0e940015da0b5d05ee877c1d5a015d0e828bd402d7c15d00a6874e8000f8e8756ba5b4000b787a1b3069da00002b3474a680076ba003a1d5a1d1d075b0154d0fafe01d3f4017960bce8705a1f8f40a005a74b5ba00068f83a5f7800d91680aac7543ab40b69d3e006d8074e742d50754ad42b28e8005a2da05740015da9a743e00cb016d142e85a382ad55e3ba74ae8016ad0363a5505a56650074af83da28385b6800ae857406dd000e8017c0e8d574000adba0b5d05e68e8145a015be06e800ed0f4560d0039ba0694162160680032222a4c1da3aaaaad6d8074fbd00e9f7a01d3ef40016680f5f1e9f001b35335743a1d01929e8e55555a074aaaaaa2a8aea81d6e80bc15f3a0a1965a05553ae3a000d56e86e80012c0d800
def x11 : List ℕ := [887, 487] ++ x12
def q11 : List (ℕ × ℕ) := [(887, 512), (487, 256), (127, 64), (13, 8)]
def h11 : ℕ := 0x14910323460cb16b024833121641d207414c960eba000019a14ba596000aedae8015d2d1c7b4700cd74056e82ba1d7145b402801b34019602baa0b3402ab3aee83ba016ba280b5d0d9603aa006806e81d57542d616ba38375f000e8d0a00ed9d01d3b4e9d001780b5d00b366874df000014b9115b0291661b6015d0e9ba74001c99b0b43a2b28a1251a2d0cd015d07c0ae8507e7c5a143ea5b41b0bfd16a83fa1d0505168526556a1d1687a36aa7434a1ba0d3a03e005ae802b34074681a005b545a69ba00034ae82ba03ba168aa2d5014d2db5d07016bae00ae8ae83a01d28b4073ab5d002f0c889954ce8f828a4a66655742d00b55475d0074c2ab2b968c8c2a8bc74a282b319320a2a9a007a3740a2abaad3313292b15545662fa38503662675aaa0b568b43a0bc74e74a00b47541568eaea800acce98b43d1dd30e9d3e01da06e81ba0741d3a29b3159ab50b56805bc5b40e816f16802b1f940e816d0ace3da1d7401d50acaad568a503a740b403a7ae0bc015b1554ae803740ad9a03a03a0bc03aae80768ae800b4aa0645982c43ed881d366b5403340e9b3aa0bd6aba1d001a7c01a64ea81f5aae8740069f002ba0d15962929488d801d365651e955403aae8a28755d1450068f9d3741ea82de2d7003e6cb40c9681b32d16832253a16aa95b1d056e800178683740e05a55a3a07b4940754281d2da1450e8f943a0024aa5ab43a74281d2d143a5a0d01b61b60343f28b43b43740b68a0b783a0bdd03740dd02d05b42ba00d05ae82f00d1957b87542d574c00740d2db40015b528aa2d02b1d383ab4a16d0a28a191d56d80575d000f5c1a50b681d2d3a0563a0703a0aac586c3ad0d1683d074ed003416aa9b31d0ed82ab72da00aa1f5740d994d99956a95d0001b57403428f40eb96a979470122361d0ead02ba2ba0a56c0e941596d1680b68074f45a07e82d016ab0a00343a1241b33f515d15d03743a7cb6801ba0dd00007476850dd50014d0b1d053476e8050d9ba01b1d000b47416003a6dd5b40005d0afda2878000
def x10 : List ℕ := [383] ++ x12
def q10 : List (ℕ × ℕ) := [(383, 256), (127, 64), (61, 32), (37, 32), (13, 8)]
def h10 : ℕ := 0x3586b45ad87c0ebaaf8000f812d41d7457c001744960034b5a68015ba0f6f03e755f00f8fb8aede016d5000006dd059b62ba003ab68f5d007742f3aaeba0006db603ae800adf02ba7b7da000b4d036e8053340178e85a00b5d169d5aee800002b61d3a3db5d00140000b59d1a0d0d2be1ba1c000b434aed7c00032c83036c29c00dd0d2d74000e800599a1b37c003746ef01d36805f4000eb74000e94d9960925800a48ae8005741a2ba1d5add016f0500e9a366e8a5d06e8e800006e85ae85000342c680b3403581f6d00b68e87003ac1b34775edb4000075d3815f281f03ae5742b74500754000e8a0668b5b74000d16068742b2e8052ccba00dba01d7347785a3aa0005745a42d74074bdd0001d06ccdb016d1579d3e0015d03da19682da2d168a2f1d4515d03eb407d6d002be17ba0ae8be8a003a6b6f000e9f001d753400a2babc0e6c0192c50049a0a59eba000b43e006d97402e800d9a015d1d37802deedaf85b40002be2800053a17403be01ba0599a0292c03af5d02dbc02b0dd02da168eebded502d5014016ba0364517af57417bf16aba000ae81dd0fd5d005a2800696b2c07401a00e802b740d86b83743e36feba0740af87cdd07c754006ada5aa0002ba1faba00dd057400004d0355f16db6ba00ae8f80e96f0000ef8e80001b32c0759383db4e80ae8ef80fba1ba0074ae85b6a800b403a3e00ee8e96f02dadd000bf8745057c03815d0b683aa7542db4003ef696800002b2505d01b28df0fb2d500ebda3f5e5af803a50005746ed003b6817af02b74000746dd0002974000dd149206ebf0f4bc2ba15f02d745742ba000eab62d5340e9db450015d05001d000003e374374b4bc00365b680e816b6515d2b7428005005f074000526b541b0af837429a1d1a5778756f0000f9d4503a0036e72d62b2baa1b7400dd5b4000375d007c0525615a9a0534075aeaf00a74bc3e15d2f0028ad5d01be1d5a055f42be0003a52e80058e800e9baca58e0ae9b285a3a16ba014000afba505ae86f80b5d01f016be0002da3a701b0015f159a16ba002d6e803816516bb7a2f3e01d3402b35e2d9a0005b6800b6ba00e81d00e90c901a2ba03641d068a46c862d74830003cbeba0069c05742b740ae8acb0032e80036cc1a29a0dd0a2d64b0009a01a5b680a00e8d064d00e96f3a03a3a295d15d01dd0716d0f6d002d740168b40059d000344f876442430b4b2c00019a1a500166d8049b609c12532644c195660a16c3743a56e816a8e1d2f0000017c16a5d0fd340a000a6ba006d2e801400cb2063644322ccc07417b74001912d550d999b2d17d7400b6d74002ba5b4000778ae802b1d0e8ad8050c88eb9c581dae800ad40d002c82c8195910db3028a4d898a4eaa815589d3a1d0e81d5323500dd280396c13400dd140644c74e83471d03666b46d87074e1d28a685a5aaeade003aa68000075d7acd00001695d019a03a0d96930ac488c8863214076ce8169a03a00ae81d88c8894cc76b4cca07541d5188ab314aecabcaae856e8003a5ae800eeafd8d02d740a0b5d02ba15f0e007578ae8154e80169d2d2f740ae800b6da0a053415f0b4057402f316d7400a4a366666652555355a06cccc68343b80e816f1ef0ae81a3a5aa02ba2d000091596a8740f5d00ae83a1d00ae8f807d5ba0074074f8ee8399a1c2f3a0768e1d50dd01e95d053a2ad5002b6e81c2d7553aae8982ba0ae80e8ef80df0e9f7b5d0003a668755d001d5bc16d0eba0000575d00001d0b019600078b0acdd0e0ead00cb075b178ae8b4eba02de3d74000001eb740fd83a2d5007402db68702f0e9d0ea9a00e87abc68364772d2ad6c0ae82ba00e8f8056e8034a1d15d28034683a756ba001f5e0000036644c2c466a192d7415f000363216ab3a0ae80b03b5d5005aed0a282d2b7400035bee800e819a00dd3a5034e1404d014b1d334007400e95f05af8e83eae800f8e80ae96ba3816d05601452e836d000c84a49340056687af80075785743ae03e5a2abae800036e815f140e8cd0f406e801d52be5741dd075400756d03aa1415f001d2d069d5341d00a0096000
def x9 : List ℕ := [1951] ++ x10
def q9 : List (ℕ × ℕ) := [(1951, 1024), (383, 256), (127, 64), (37, 32), (13, 8)]
def h9 : ℕ := 0x14848844124325268280343212330ca94490ec92025804960005d02ba2cd00296c05d0d962ba000d7401ba16b2515d2801b2d50ad5caf838a0b5d0e015b2058cd1cd5a0000ebe002b62ba1e8053a00bca052ebb740079baa0037541d0140362641a154a58853e0e81a741919228746c851baa0ef0001a1a36dd01d7c07d7daa0169a2d77c0756d05b45a01400019a0e002d2d6d8755f7be9a00fef0005e02f000e057c2d5d0003ab5de00ecf004b0adb06dd0075cae857416ba00056ae8740016d0017c1d00016e680cb069ba001a3401662c52e80b61d34800743aaef000e5964005d0cb20fb001783aae9b4000e9032acc2956660197660d9ad550ecddd178bc57400065598767d542b35742de7c02d7402f001b356d682b74056e8016a8d968742fa02b61c00f8ba1c169b5d00035ba0143b6ba0055af80000d92c073eda0178024b00ba3a3a5003474009a0e96da680056f816f01d2805a740013c1ba178ae83aa02ba14d0eadbc2da2800af85741d02ba5f68701efb6a8000bd5c00eab8b7d0a0a2d742d003adf00a7457400eaa9911b50362561d0b56be0091b07c74502ba15d0e81405a5e55a1d5b40e1da000e97d00a0494b41d0a1b600b568034ae803a3433414a590ad98036836ac86a159b32d5058af8001d2cd0016cb00af8f80dd000b4ba01b7450ae8e8f8e8eada0000e800cb6001641d61dd500eb36036a42cc3a05a6caa5637a073a50007a6f016b740e8140cbe00566c361d9d9824ac70d15b0da9320168913603226c566654016ba03fb6800048dd0e99360016d0bca683aaeba0005eee81fad6e85a3ab78007bdf002d340a685bc1f5b400001680574169d0e01d5a680f8ef0ace874002d742d65800003a771d7740fd6dae807b6d00000f8dd0ace8005a3e14ac66d45e6374156ab74014d02f740016a9ba03a156de03a28b5d03da00b405ab4dd003a5340e0b69ba01e807477406e8a6940075eba016d0b5ed7c16da0501963bae03ab4000ae857416af0ae8000035934002c74a38a6be01400
def x8 : List ℕ := [15607, 8191] ++ x9
def q8 : List (ℕ × ℕ) := [(15607, 8192), (8191, 4096), (383, 256), (127, 64), (37, 32), (13, 8)]
def h8 : ℕ := 0x5234c2a9a0334074dda281498d8e996c052cb000dd32f8006c0acb4ba00ba1f7c003a06ce99ba280d9b15b203642d602cea83a648b582b7c0003640b36c82803aae97401ed757807bca01dde2dbfbe00002f0017adbd796aba016aa82d3be0756de02f38003a0000d997407adb036c8bd803242b262b56c73a0002bb6d002b36c5b4178078e8b5d0dd01f8dd0fc52c322700b5c05abc016abbbc05bc16d00b59a00380bcf8add16da2ba0005741578075de00742da0001d3740fadae2d7eaf82b740f8000e96f740dd01ead7416f16de0016af5ae05e5b400574000dd0aaf780017d75c7b6f01d5ab5c02ba0002fabc70b55ba07405743abc00b7aade07415d03db43a01c57438b68745ab55c05742f028f785aaa1e816b5a16ba03a37400aa01ba1568f41599a95cb54e2aba000cd07b5b3e01dd28015a955d03ac3a1b6401d16ba056432ec06c553a7716daf85a00bc000e9f074af8b78b569f80016f003d25a0ae81d2f3e00bde8a5ee1d0ae803d5aaa168b2ad51685a3a5a0e5a0b4bc00e845590cc5287b400e81d2b82fabc0e9d2de005b45740e8e99a000e803dedd002b7400668280a696f1d016f740dd01ead7416f16de756d00005bc5ab4e8015d0eaf85745aef800057c0057471ba0e9fdbc02d50155d02f57542f73aa65b4005a00f68700ae8555740e96f02da00056f80e9665801ed340e0ae85742f179d500f6da07a2dea000019a07450005d740296cd000d740b6d1680b5d1c2d00ae954334280034683aa3aa5d005f0dd7001b5eacae8515d16adb400aea81eb74074002dae01b63a503ade074b40f801feb4053402ba2d5ae8015d50001cb340df72e81a5a00050575d00eda03b6dae8001dd014058f8ba0ba57c00035f05bcaf8a016aa809a0f8e8e9c0f8696dbc0b78003e5740ae85abcb685a074e028381f3a1a57401f5742ba000b55f0ae8f6ba000ea815d1699a0add0003a16800e2baaeaba014003b1b0d8b54c6ce1f143e2b6302f5a0e80e9683a016a99557a874a19332a9d0eb0746d836b4e8000add00b58aaa52bcc552b5ea2ba02d7405ac3a0ae80b785743ab680ae82ba05743a363a500ae83a001f2aba15d1681d5015d77402ba002da2d5a77416a80017a836a36705a1d1eb0d462d5d007241968d0e815d145741dc01d507a754577805078d40b6d16ad500b4e9f01c16d740b540d82ad15b3402d740743a168050
def x7 : List ℕ := [61561, 30781, 15391, 8191] ++ x9
def q7 : List (ℕ × ℕ) := [(61561, 32768), (8191, 4096), (1951, 1024), (383, 256), (127, 64)]
def h7 : ℕ := 0xc9202c836440d930c8d330012442b6602569816264ac3a1d0058992b0e8740e9ad51b39d05aa2d50002d2f800d297405d0dba0adf00000b3406e9d3abc00574e1d07400c89d2c0dba01ba06e803a66a58ac874523661d1d1d0015d0eaba0f7874e83a7b5b602ba16d16ad7a002f5516af2d00016ba014000fabe2da2ba15f2b74007ce00074dd0ead0001d55322560dba95d074e803ba740b68b7d0005ae80755d2f5bebe0000007c7400c94b780dd00e87ac3e2ba2db5c0074ae856e816ba05aa00b5ba01ef1c03ee0e8ed6c00293e7430aa7159959a87c73a803d3ba7402d7400f83a33aae8143ab6d200b782d5005b5d5f400385af82f02b529193158cd9982ba07665aa50064670056ae861d575d0003aa1b3158e8000c9d506f81ba064e741d33ba0b780f4cb4e8a1d51d16ba029b61d2be16d0000af85f6d740002b1d51ed740b68e016d7434ef001d2800b6d03d3b740e8e9d077457438005bc15d0b6857c2d7403a5bc5ea0bc00b4ae8005b682ba0007474a4ec03ab7d740001d5ae801eb3a5000e9405742d7402d747bce97f51fa9c280003e5add002d6e81d5b6816ba00e96ba03d00000168d0d8e945ac2d2ba0bc016f140ae85e0bcb6d002d5a416d7c0016da00e805edba05ae81402db5d0015b0acf483403ab6ba001ed7400b46d6853ca000e8e8016ba0e9d169a05b4bc0016d16daa00bceb69a06ad754000005741d3a2d740a001b340b59a005743dee016be05742d703df5d016d168f4077401d3a0016b3400b6db5d2de1680000aeba00000c89b2c0dba01be06e803aaaa46c0c95474a75400b15d0756d001da1c16babc02dbc0574681d2baa28005ee05a7747402d7401d0e978fed00ae816b31599979d0e86e801d969d0e83d55e003bc3802b6e0df01be0b4e8363aa143663653a01d539d5b41df3d340000b457c2d7402da0f405ae803ae800edb03d006c90e815d57400ebe01be0ec474a0c94e8a3ae5a7168064a2c3a39590c7541d2df6f70002ba0bc145e741b20e85a0add00e940eb0b781b0074747407740b6f001d60ef0366014b1d06683aae805bc5b6800768500d9e0757417bad016d74005bc017a9ae800341d22b5aa06cb00aad985a745a36563a35057474b400f6d00703abc0e816f0ac741d28d0b2be0000322a7aab5405d075aae5743aa1d516d0178f4000b332b6246c0775ed005b6d005b68029741d5d92b0292b0e856c71b53874b78016d7455a001d0ea05eaab782b20e03a37405f403674ae8142a9d73b8dd01d2802ba070
def x6 : List ℕ := [8191, 1663] ++ x10
def q6 : List (ℕ × ℕ) := [(8191, 4096), (1663, 1024), (383, 256), (127, 64), (61, 32), (37, 32)]
def h6 : ℕ := 0x295662b574c4c5501f0b6168dd0aeade00eed7415ba0ae9ed340000000158eb0d4574c51ba06f9816f8056ad8fe81d01f55a3a0d8ea8ace94074ab4bc016ba02dbc0074bc00db296f0a0f401d65b42f001deb5d03e7574000f9c015b740af9781d0076ba01401e1ba16ba2f3a2d2ba1781d002d1d0015f0b60db2281da3dae82d74000074a5f017c37dff00016ba0fbdb4002ba2d2d740e96d7c01780056e8168e96f016f0ae82da1df2ba005b405bc00574af805742d74bca05e005743800756d05add00b5be000006b7402d342ba16ba0037401d1d50006ccadf0775d0032d801d0aebe0280cb20527661b75312362be0a680d0159d50eabe06e81d2d7403aae80eaba3a2d7bc0005bd6d0a03d1d3dae800003d740f5d7400577815d380000575f007cb6ba007a37457403ab782d3402b2c056c3d1d2ba2ba01f2be0b7b8380015ba02f0e9eba7b4d0000000ad856ac15ab0eaaf700ac5945632c0ae8b6d05eb55d740000b6857680ed145eb42d2d5000af800b4ebdedb405b5d0ead0a005743803abce800bced0ad94c884a1499959aa86cccd6aaa83be074dd00756db40000654740168bc00eaadef6da000b56b740002b74057681de2be534000ae8bca683f37401ba156b80015d02be0057c1da2df780016db7800e3a00c994e0b782f3ba3741ded05a000b6a80039d57402ba1d57782de756f00b54e8e9c000074056e817978fc01d15ba05b683daf6a800ead3ab402815d0eb5681ed007057c2dbc2f3de280e0b6d01d781e82f5a01d2d7c15f1fde5b78000000092c06f83b74075eba00f6d03be57403800e95d01d566802d740f5ba016d7405b681d5a00014d0e9d1d2f2d5af800005a74b4f6d0016ba03e5740280e8ae81f7b5d01c1dd383a002d7bc05e0bce800e9d0eaf07401eda6800ef85ae8074b40057ed74000001db603aae82ba1f5745741c002b340cd0eada000065d056e816920741d640655856b4e801d5b400dad0aaae8bce8e8074bc0e97805aea16aaf380e947a286d56b600b4a0dba0001f3dbcbc00b68742dae85b5d0a002f000dd2d6c00ea1b1f1d2f5b545000f95da00ef0bc0502baae8169d0016742b62b61d1d001b7a17aaba016801dabe15d768003e03a7d5d002f0f9d3aa03a76e800b6875e740e029a1f700bedac5ac374b68075b5c000069b6c0a0575fd6a001696ad5a0016b7401db46cb5f00002d1dba1c5ae959180048d877662b9402dae803a2d1c00d95b60bc06cf9d3365a281d57457c2ba500076cf43a3a3a0b6da005ae80eeead7400b696a82de00b5d15d0077c3be0382f1696f0e516d0e000009315f03ba0eaba01d1d15d02be17ad5b4003ab79d00af8bdf0745e00f5dc05741d2ba01d36b40f68f402d2f1795d0a03b80e816bba2d7a01d5e1697ada1ba05aa038143af6b74000e80141a66b69055ae81be02d15ba06f800b740091d5eade8074d9d3a00036d600ad682c363d61948d4a8a2d36507b47afc0e95c0696d05e06ce83653a3a00d95401f32ada3d05a2ba1e81b532ad17ad0a34e03e1e9d0e85aa65bd40b40ebb400e3da15b28a38aed03daa282bae800ef0e9df17b805016de28ae80bc6c2d2f3b4503bba05e5a003a57015d38b402d5a74e15d0b45ab5d000ee83741c009614e96be016ba05755d3a002daa17807b4e96d03aa000f68b403f3aae875402ca0057451d15b02da2d6a01f0b4b4e4cca557402d002f0a4a743a2d732da7ce803a3a700f95d15d1dd000b5d001e9da032d3a3ade05740a03a5efd41a0032223137660e86442d517856e9802b662968ae800b5d3a03af5400b41c8899151983a2b3332951b8b40eaf05ef6d168029116a983623616d30f45a03a8b780761b3287a70191098cd4894552b33332b35555159aaad57140e9f03aae805eb6d5b4000b79f01d02f3a03a0e858e282a932aabd034741f0ea8dd000ea85a7ce805b45b402dae032ac51b5a07bc52f5a2d075b4282d0159d3350dab0556b4d456b541c1d37405f43a2db4140ed0e85aa0ae80f9782d65a03bc076eb54a76875a016d1cab4740143a5340e8fc1961b5001ed15d283da02d05a005e7a5b40ecc73a02d5282da0bc7c3a14012c0363ab681d574007c741400
def x5 : List ℕ := [262111, 131071, 37591] ++ x6
def q5 : List (ℕ × ℕ) := [(262111, 131072), (131071, 65536), (37591, 32768), (1663, 1024), (383, 256), (61, 32)]
def h5 : ℕ := 0xe98dceaba0159a002ba1d36c56db02db40002bae80add05add00e8fbdbc00b568002ba1d7e0169603e341b3a70bce9b20b48acd9805ab78000b4b837c069ba00e8dd0b48642acc00b5b60148d986ccacaa0566551b3761dcbc16da0056666d41d0e8742daef0a00fdd0b6d00000dd0ef82df5d0fadbed00002ba1e805ae85e3a70f9c03ba5e000ef85b7940e8b68000ae83273635602de1b3d1da95d0ea3a3a0005abd5d57405e3af005aaa036635ee2b553ad338ee8168056555ae2f057407cb7805b407a571681d1b000b683741691b3158ceaa801d3da056555aaa16d005742ba0015d169694b4e85eee80ebe038b40016ad614eeb45eabc5a139d6800e2d32ad07d4e2b2aa803651ba0755d5bc00b68e9c16b8007eeaba00e81ed0e945a0b5ce00f5d36b400a6874e8d291b30056e82ba2daebde003e00015b2b281d50ad4ae014d0ebbaa7ae82be0016db5f000703a9d28e83a16d51400eb2c0016daa0add00e1ba60ba05755d005b6b7c000574193661b35aa0363365516a9b3a1d9a0ae82dab680757aba15d16a81d16a80000e96d05b4a1d28a0bd5d001d3a800149a959b8f83d12a9686dce8b42d557415ba001d3a179d1c01d2d2ba00eadf402fa3d05002d557572da0755d00ae87540bd450e9fb402da2d016da002b6db015b345f6ba000015de0574b740005743a3a5ae82ba0015d3b401545e0007549600cb077cf85743ab40003e562ba00ad5d016ba3e007743a01d96f03be00e9415d3e0707f78574281c16a9ab1cb55be003a74052a456a414ab03aa1a9362b1a06dc0b54eaba03e0383af5d00bc1787545aaa282b740e8743a3a574016ad5a077c2da1d501df0b6875403e6d940365aa50e9401eba07ce015da287a5aae0bd43b65a50b4a3a00d8b4002b729d51eaad0ea8b405aaa68ae80b4574016a857414d0a1b60eba001d2d168075682be1f7e015d0e9ba1c03ad563a0065803da77003801d5add0019a1d3e017db405a342d7406e857c2dbc03a2800746de82d5eacae851d3800b4eadaaa01d5502f00b56ba057401ef02da52d16d050716994ed4007cbeb3400b5901d5005b5d75f00002fe3a1d000bd5ba01416ba03a56d806465057c003a743aae807401dd66800347c1f1d50057eb740000
def x4 : List ℕ := [103, 61] ++ x28
def q4 : List (ℕ × ℕ) := [(103, 64), (61, 32), (37, 32)]
def h4 : ℕ := 0x12112089046c886c096006c2e8259f0056ea8016668012c305012074d06809a15b1d02d29a05ad93400068dd1406f82ba16bf015de7c0003ab492c0374f7803a7f6f140e80000dd7401d6dd001ab6f05eae8a001a7b6a81ba2a8178b4016bac0756ba180179d2ba00000b6580e8d2daeb036f81cdd03474a015d0eee015d1d2d7400156fa15d03a3aa02d1ce80075e8002d75ba0b7da001d380001dd06d9a5b68000ad9a180b06ac464b056f80743a02d8ae9606e80049602d6c3a03a74e85741d2f015bb4016f1c003aee85743f05742829a1785742806e8e95f000d001b0b740dd1d38a0052dd01b340e8000694d7c01af81b340005ad7c0f5de00b5d06e8e0a00e95f0bd5d740001d2d05b780b407037c5a0e8f8002583ae8006462d464ac3a06e81960db03e52c2d740149a01ba1e8007597400012c12c075cd6036e81de0dd0b6d00003481b20cda8c960a5d00e875780e0166805d06cd16d740006eaba0075ef700e9d0a0032b55ba02b74002df069d5740005b7400d9a2b74003ea6cbc3aac9402ba2ba02ba1ba002d574159a00d948a29d55286cb45003742a8bd43a0161a5a0d1d005642ccc03a1d5528b4003e25832df002cd01db5d2da0015d1680076ba057685f5d00005740001b1317f16d5bc006cd03b6de0006dd00dd0fde0016f3a0b5f16ada3be0003b6d014334b68d2a80037e82800ac852c15d01a5a49a00003a29a7c281d500162b6680036274c1f56e80ae81d05b0eba01d7416ba16db5d07cbc00001dd005a5d000b2b274c16d74001d5a6c6ce19561d9d501b296bb400b5da01f8e00aeafb79df0fb850001d1a2ba16a80500374e9d2df5ba000003ba00ebe0dd05745341b2f074003a00775be000d98add03a5ab47c74016ba03a574002f01ba16d3400dd0346e82b61b336600eb50366552d0007cbcb541fa8074f4074ea9a00f785a02d525616a9697850074a1b53a95aa9d14ce4e9883a1d3a0b45a1b05a7ae80697800e8e9f03e56e8017ab8002be1d2d7401c16da02d00574e9e81ebd06cca3a51ba03a754147003e066802d1d2bacb0015ba00dba0b5d05a68178005ae837c002ba19a03a0a680e83a7c00d006801253a1450
def x3 : List ℕ := [8191, 6143, 823] ++ x4
def q3 : List (ℕ × ℕ) := [(8191, 4096), (6143, 4096), (823, 512), (61, 32), (37, 32)]
def h3 : ℕ := 0x29a0b0a34ad9a057474034000dd3401d25b3400076be34df0001d3af5d000d2be0bfde0016f05af80bc00340192dd00097c0b6d34b5d000b4016d2c280ba2807ad9601f3740768014b00e28064d89861644299949d510644ebba02c68180ba1d745aeba00007c52e800960074ccb68ac8ac81d148598edd941e80bd5d16d003eae8a07d5d1401341d7e3d00fc685550e80248b045755d03013c0e8a5d0034569b3a06059b04d9af15b1cf9bb6dab400001a01d13abc5e755d7c000340eaba06755bac015d1681d2d1696e80385aabc05b6da000037469d00f9962bb6ba0a007474ae8057475d00000eeba01d741e802e876f00ede075400eba02dcd0dd16b7c280001921b9668029660b64b000dd3a0b5d074b6f5a02d5a02daf874b4eb6d00000001d03a680dd3a566d4159283236a1d6dd00075cbdb22366005eceac6b5543a0051c000b5d16f016be07407acad81a06d85656c16d7400b6ba5016ba0e9d3a000005adba006cadd0bcae8a000fc5503745bdbe000ad4ad8506cc6a466a1b53657016b946dd5005a53eb6805aa00acc66ccaaa2b53341ba07f6ba3a03ab681680001d5b4e800e9554e81f0ae901b2b3b1c1b2aaa9d59d0e87b4168ac55882a552d15aa8e83a5aa0a0e54aa57705016d0550dd05ac71b3ab2b071781b19579d03da14ead00e0b416f0b4b780074f874b5d05745745eae80002fb54d0e8002be0ae9405aa7c16802da1d0f7dee9ba00001f5b41403e5b403655ac2ba03a3b43800686475ea2c00515f1d2ba00015d3a0b6ba057c29a57c02a8b5f02801d1d5740b4f96de005acd2d0005f4746683a34b685bc00e0f5d000074aeaba1b3bb4000015d03a745b5d0e8000741d5ae800ae85bc002b74ae8a016d0b4ef850141ba15ba1d6a8b4016d74007406c4ad8614b6836757ba755d00001d074a475456747803d62b52d53d3c050e8001d1d14d036b41ba0002dbc15d3a00fd6806d853a3a56580bde80a6801741b7a1d3a61a50007c1d735ac5ac0c3d7407a680f5d00f5d0057457456c003a5ae85af68007068e8aa2ba740742ba0014d2f3a000dba0ae8d003742d5eae85050f9cd074a0ae87c015d077400058cd15d006ebbc00b7d017da1d00f6d50b4716f169c700f8a66800
def x2 : List ℕ := [524287, 131071, 24571] ++ x3
def q2 : List (ℕ × ℕ) := [(524287, 262144), (131071, 65536), (24571, 16384), (8191, 4096), (823, 512), (61, 32), (37, 32)]
def h2 : ℕ := 0x5632418246c321161305323221b202522a44c2936606293566618c8c886aa4cad54570e0bc03645ad83666f8533c0006c74a2d60d99d6e8066f00dba7c0015d6e9f0007a6474681f7c0064ea832c3a1d53414d069ba001a7c1d57400074d03a37416bb6ba000eda005ea2fe0029a1d074b01d2d2919405bc5a0fd416da2d6c0075cb4eca56e8016805743e0e9d0e516af140ead0b5f0ea80515b06cca36357ce8a2de3aae800ae96de000ae9dc017d05bc001797b802db5dbc000b5d01d1d06e82dae80168000ec6b5542b5743a076ba5a38016b668add0000f43a3614552acc36675540a680036755d5a74e874dd0000017ba75ba015d0b6d768016db4003d6e82b7403a0000016dffd50000e83a125a41eb600b5946caa563a07434ede0005b6d00aed000005aae81b60ae8000034bc5ae83d745bc178005e774e8039794d014d02df6a80b56d0074f5d005b540005b7da346e81d5b680000b6d03d02d74b7801df0bc168016b0a754cb68a1c364299d064d90c1b74053a76ba00036f471f158e9d15d016d2c02d7405742ba1d5002c64a0d9995d015a94b74017c02bb4ae83af5d005ae82ba2ba00001d1cbc0563e0acc6b5545282dbcae85ea2de1c00703af742dd02dbc2ba2d7405bc3f3a505aa0000016f01eaa9d2f57402be70574e0ae803742ba05740ae874e8694001f0f683a3a05aeaf02baae800b43abc280074e874e839ad619560b58b680ae8285b429a3be0074e8add07b78000b1d0ead74016bd740b40e968ae85aaeb8500015ad5068b557b95fba0050a1d3ae803e38574f78ea800e9df380ae80074dd01f715d2ba00d95d007c0b6d05740e8edd028057578a0ea9c5e7bdd3a000b5f000b474a282ba17d03da574b7d0003a5bc002ba01490b4b4d7a874e817a805007ecba074d03a3ac0d9603a5a5ac3e00ad949415d0b4aa0001d5b5d0ae801fadbc00016adae803a2ba001d1d0b4ae87403a5afc2d502b5e2d5038ea9680056e80d14b192815d0acbc1d1f0dd01795d0b403e5742de00534168001d1d37c003e005bebe0ae8000e8f8eaf340016959ad550bd5568003665e7c0be83805a5b7801da17d1d575c0755f0003a3e007434743e00574bedbc0001fa87474e800e96d7c2fa1d2ade00ea802d74179c0003a668574bd7805745a6805ee8015d000add050e9d1d1f00500
def x1 : List ℕ := [751, 383, 47] ++ x28
def q1 : List (ℕ × ℕ) := [(751, 512), (383, 256), (37, 32), (31, 16), (13, 8)]
def h1 : ℕ := 0x3a64b0592c0055756bb6f000e9d74e874ba00b4747cb5d007ae81eba0f78bce000001ba2b6a2b7416ba0742c6e80b5d03e5b780b78bd68001ef2d77c00574374285aeadb68000eda01681d03a0002d7c0ae8383341796d1eba007b42dab4eb6807b455743f0016d55eb682da000169796b8001ba0b6ba016f001ba074756f003dae83de1ea805bc2d7400000005aeba7400eeba0eeb3401ede0e9de0016ba07bc5bc0b40000005341ba3d2e8014d7402d6ed34005ae80582f81a374535b02baa3a5ae8ae8756f00050e800002496005992c01343adb003adb006ada1d2af3800037559f700590acae8340f9d37402be0756b74003fa1d382de2800f596281b3d1df0745b5d005b6d740016de2d2ba05b545a281dd0756f002f1d28741d02d01dd2f02f5aea805b6d0b787016ba15d0e005aa002f00dd072d1d3740159a02be0014d0755d1d7403ab6ba000003d75d0016d7401c0e8f857400036ef83a037c1ca6875c2af00746e81d1d2ba001c02b0ebbab6ba03ab5c1f0000b6d00bcb6d07c5bd780e9783a3a70e9c5002def87bc0016ba15d0001dc0ead75ba0002be00ebba705a05aed6e80003e002eab3741a0024856582c0363aa1d366801f1eaba1d034f85743ab403747e00052ccd001d074741d02ba1ce8002b0f8e94557ce01d3d1473434b6800158f9d37c057402be16d740143a02dac53475eea02b3470adf01c02d500375d0159624da80121f19a0eabab5ba00003ab5d0007c7c7d5d0e074e8ef8700074743e3aae8015d17ad2d500b5402de14001a3a5668015f00001d96daf80faba1d702da14015d03da02d714016f34ef01b26802b6e80ae8f858002b7401d02bf4d02da2d003a5a0280d3759a01d57540aeabe00ee816800005b6815d2b6e806dd05bcb680003eeba0056e8e96f00034574c740ac342d740e574000e94d0c756f0029a195d01d3d1e87401d5f6baae800015d28a1d43a00eadbc0074bc2da2aba0145a57400005757da007cd0b403aae8a05ebc00075bb5d0005b7d03be77c3ee014ba0eba0019a0a003da7593400b5ba1d0d2d742f5bc0000ae855e00743475d0b5d1400007741ba001ce06e8aaa0b7ba014e800
def x0 : List ℕ := [31, 17, 13] ++ x46
def q0 : List (ℕ × ℕ) := [(31, 16), (17, 16), (13, 8), (5, 4)]
def h0 : ℕ := 0x52cc9674e8e8d1d52e80ebe0af80000001961b649868ce80033c16334d74000743a2d87346680add74016ba74dba000d2baa0a03babc002e83aad806682baa05b7805bc7eb78502f503abf81d50f6de02f145ae74003d740001d2b6e800e801e0d1ba015d074ba0069a01d28d9d07ce74e8051680001a363a574ae9d001d00ef06e83e16f03ba7a0003d015b2c29a0e800ed3a6801f29a03a5742b7401ba033415d0a0e02c74d03d500325807d69a000d034e01ae814d0e9f34a000036345a78002b29a01b2c4b06ba000ae892c0dd163aa0002db016347682ba6815f2de00df0014019a14ba0343742db6800b5d02ba7680002be0669f0000d34d000b3457402b6dd000163740db068f803e2bd6e800ae8014b02f0002e806ba03aa006e9d3a0001d56e800d2b74e83db7bb78159a0f5d01fd38bd400002d2de5ab6ba0005b6d0000006ce2e8374bc2da16d5742b2c02d457456e805a7457417f005ae8154d000d94e8f82d2be3ba015d0a00e9da074dd005a02d534000b7978ae82de2f5a005e0000f6e800fde0f40d00014000524d00658b162680016258a680323a306cb02b268015b0b2c00575ba06e8f5f0add0eb740000003a3e77015ba1b74017ba0574ebda0077bd5bc5740003a1d2aba2dbc00e95d0016b1d51c5b42ba1ad703a5f6da0ae85000bc00f5dae8015f3d7c0b78bc00003d3e6e80b4d0005a000ed000784d0f68ea0075790dd0e9d3a003a74e8006abaa07743a50159600169a0a5960b5d07c6d8e940f6aba0ae82d550f69dd074000000004b0342ccf00a686582b755d0000059b2c014ba740e8eabadba2d0072d740e9f07400050034e4d065be005b06695d2802dae96ada000add0000015b06c6c161740074dd0bdb7340343da074e85af800e96aa800037407436e8145aa1d5ae823e034aa00076cdd0e80dba3a83674e9a07d59a0af85742db7800005b6ba000e80b5f03741d1d1d0034a005af8e95de2800ea95f0e8bd78a1fda145a280345ae83d7540006595d60071d51d2de034dd002f05e74e978074ae8501f0b5415d0e8b56db401c5bc5ee055b474002f75003acd00e742c1ba14ef870e96828ae96d7c07400777f40159614f78e28b68ee755d02d000694007583add03a05b5403d7c0f800057eb63aba2ba0001df2d2c74dd3d740068cd03baa2db415d1a0ac28000005a73a755d754001f0ba0e82b3aae8af85ae80745aa740003a3aae8056e817d74b4b5405b4000db16de003a74380747beba574280b69a0005b4002d3a3a6e80000258335980eb0afa9d015f53a0ad6d3a05ab55d05b7800ae82d3d57400001d663feeba00668380fdae80340acf968b457401d9d1d0a34a034a7400b4d015d0aeada00169d01d50000e9e9a0ef5f03e0000e8d024a83263a12c02cd00000

set_option maxRecDepth 4096 in
private theorem c0 : (search [] 80 32 1 32 [43, 137, 257, 547] q0 (succProd x0) x0.prod none h0).isSome = true := by
  decide +kernel
set_option maxRecDepth 4096 in
private theorem c1 : (search [] 82 752 1 752 [] q1 (succProd x1) x1.prod none h1).isSome = true := by
  decide +kernel
set_option maxRecDepth 4096 in
private theorem c2 : (search [] 67 524288 1 524288 [] q2 (succProd x2) x2.prod none h2).isSome = true := by
  decide +kernel
set_option maxRecDepth 4096 in
private theorem c3 : (search [(x2.prod, 524288, succProd x2, [], q2)] 68 18515 1 18515 [] q3 (succProd x3) x3.prod none h3).isSome = true := by
  decide +kernel
set_option maxRecDepth 4096 in
private theorem c4 : (search [(x3.prod, 18515, succProd x3, [], q3)] 61 644 1 644 [] q4 (succProd x4) x4.prod none h4).isSome = true := by
  decide +kernel
set_option maxRecDepth 4096 in
private theorem c5 : (search [] 64 323125 1 323125 [] q5 (succProd x5) x5.prod none h5).isSome = true := by
  decide +kernel
set_option maxRecDepth 4096 in
private theorem c6 : (search [(x5.prod, 323125, succProd x5, [], q5)] 71 24307 1 24307 [] q6 (succProd x6) x6.prod none h6).isSome = true := by
  decide +kernel
set_option maxRecDepth 4096 in
private theorem c7 : (search [] 65 61900 1 61900 [] q7 (succProd x7) x7.prod none h7).isSome = true := by
  decide +kernel
set_option maxRecDepth 4096 in
private theorem c8 : (search [] 70 15608 1 15608 [] q8 (succProd x8) x8.prod none h8).isSome = true := by
  decide +kernel
set_option maxRecDepth 4096 in
private theorem c9 : (search [(x7.prod, 61900, succProd x7, [], q7), (x8.prod, 15608, succProd x8, [], q8)] 64 7937 1 7937 [] q9 (succProd x9) x9.prod none h9).isSome = true := by
  decide +kernel
set_option maxRecDepth 4096 in
private theorem c10 : (search [(x6.prod, 24307, succProd x6, [], q6), (x9.prod, 7937, succProd x9, [], q9)] 69 1308 1 1308 [] q10 (succProd x10) x10.prod none h10).isSome = true := by
  decide +kernel
set_option maxRecDepth 4096 in
private theorem c11 : (search [] 59 5158 1 5158 [] q11 (succProd x11) x11.prod none h11).isSome = true := by
  decide +kernel
set_option maxRecDepth 4096 in
private theorem c12 : (search [(x10.prod, 1308, succProd x10, [], q10), (x11.prod, 5158, succProd x11, [], q11)] 75 297 1 297 [547] q12 (succProd x12) x12.prod none h12).isSome = true := by
  decide +kernel
set_option maxRecDepth 4096 in
private theorem c13 : (search [] 51 1048448 1 1048448 [] q13 (succProd x13) x13.prod none h13).isSome = true := by
  decide +kernel
set_option maxRecDepth 4096 in
private theorem c14 : (search [(x13.prod, 1048448, succProd x13, [], q13)] 62 83046 1 83046 [] q14 (succProd x14) x14.prod none h14).isSome = true := by
  decide +kernel
set_option maxRecDepth 4096 in
private theorem c15 : (search [] 67 6122 1 6122 [] q15 (succProd x15) x15.prod none h15).isSome = true := by
  decide +kernel
set_option maxRecDepth 4096 in
private theorem c16 : (search [] 68 12242 1 12242 [] q16 (succProd x16) x16.prod none h16).isSome = true := by
  decide +kernel
set_option maxRecDepth 4096 in
private theorem c17 : (search [(x15.prod, 6122, succProd x15, [], q15), (x16.prod, 12242, succProd x16, [], q16)] 72 3062 1 3062 [] q17 (succProd x17) x17.prod none h17).isSome = true := by
  decide +kernel
set_option maxRecDepth 4096 in
private theorem c18 : (search [] 59 5460243 1 5460243 [] q18 (succProd x18) x18.prod none h18).isSome = true := by
  decide +kernel
set_option maxRecDepth 4096 in
private theorem c19 : (search [(x18.prod, 5460243, succProd x18, [], q18)] 63 159574 1 159574 [] q19 (succProd x19) x19.prod none h19).isSome = true := by
  decide +kernel
set_option maxRecDepth 4096 in
private theorem c20 : (search [(x19.prod, 159574, succProd x19, [], q19)] 73 131072 1 131072 [] q20 (succProd x20) x20.prod none h20).isSome = true := by
  decide +kernel
set_option maxRecDepth 4096 in
private theorem c21 : (search [(x20.prod, 131072, succProd x20, [], q20)] 63 12250 1 12250 [] q21 (succProd x21) x21.prod none h21).isSome = true := by
  decide +kernel
set_option maxRecDepth 4096 in
private theorem c22 : (search [] 69 3302 1 3302 [] q22 (succProd x22) x22.prod none h22).isSome = true := by
  decide +kernel
set_option maxRecDepth 4096 in
private theorem c23 : (search [] 70 6144 1 6144 [] q23 (succProd x23) x23.prod none h23).isSome = true := by
  decide +kernel
set_option maxRecDepth 4096 in
private theorem c24 : (search [(x21.prod, 12250, succProd x21, [], q21), (x22.prod, 3302, succProd x22, [], q22), (x23.prod, 6144, succProd x23, [], q23)] 64 1242 1 1242 [] q24 (succProd x24) x24.prod none h24).isSome = true := by
  decide +kernel
set_option maxRecDepth 4096 in
private theorem c25 : (search [] 72 1532 1 1532 [] q25 (succProd x25) x25.prod none h25).isSome = true := by
  decide +kernel
set_option maxRecDepth 4096 in
private theorem c26 : (search [(x25.prod, 1532, succProd x25, [], q25)] 76 384 1 384 [547] q26 (succProd x26) x26.prod none h26).isSome = true := by
  decide +kernel
set_option maxRecDepth 4096 in
private theorem c27 : (search [(x14.prod, 83046, succProd x14, [], q14), (x17.prod, 3062, succProd x17, [], q17), (x24.prod, 1242, succProd x24, [], q24), (x26.prod, 384, succProd x26, [547], q26)] 68 74 1 74 [137, 257, 547] q27 (succProd x27) x27.prod none h27).isSome = true := by
  decide +kernel
set_option maxRecDepth 4096 in
private theorem c28 : (search [(x1.prod, 752, succProd x1, [], q1), (x4.prod, 644, succProd x4, [], q4), (x12.prod, 297, succProd x12, [547], q12), (x27.prod, 74, succProd x27, [137, 257, 547], q27)] 92 38 1 38 [43, 137, 257, 547] q28 (succProd x28) x28.prod none h28).isSome = true := by
  decide +kernel
set_option maxRecDepth 4096 in
private theorem c29 : (search [] 64 4832 1 4832 [] q29 (succProd x29) x29.prod none h29).isSome = true := by
  decide +kernel
set_option maxRecDepth 4096 in
private theorem c30 : (search [] 69 488 1 488 [547] q30 (succProd x30) x30.prod none h30).isSome = true := by
  decide +kernel
set_option maxRecDepth 4096 in
private theorem c31 : (search [] 56 52515 1 52515 [] q31 (succProd x31) x31.prod none h31).isSome = true := by
  decide +kernel
set_option maxRecDepth 4096 in
private theorem c32 : (search [(x31.prod, 52515, succProd x31, [], q31)] 82 752 1 752 [] q32 (succProd x32) x32.prod none h32).isSome = true := by
  decide +kernel
set_option maxRecDepth 4096 in
private theorem c33 : (search [(x29.prod, 4832, succProd x29, [], q29), (x30.prod, 488, succProd x30, [547], q30), (x32.prod, 752, succProd x32, [], q32)] 91 140 1 140 [257, 547] q33 (succProd x33) x33.prod none h33).isSome = true := by
  decide +kernel
set_option maxRecDepth 4096 in
private theorem c34 : (search [] 61 2987 1 2987 [] q34 (succProd x34) x34.prod none h34).isSome = true := by
  decide +kernel
set_option maxRecDepth 4096 in
private theorem c35 : (search [] 67 92133 1 92133 [] q35 (succProd x35) x35.prod none h35).isSome = true := by
  decide +kernel
set_option maxRecDepth 4096 in
private theorem c36 : (search [(x35.prod, 92133, succProd x35, [], q35)] 67 4832 1 4832 [] q36 (succProd x36) x36.prod none h36).isSome = true := by
  decide +kernel
set_option maxRecDepth 4096 in
private theorem c37 : (search [] 74 4832 1 4832 [] q37 (succProd x37) x37.prod none h37).isSome = true := by
  decide +kernel
set_option maxRecDepth 4096 in
private theorem c38 : (search [(x37.prod, 4832, succProd x37, [], q37)] 80 1895 1 1895 [] q38 (succProd x38) x38.prod none h38).isSome = true := by
  decide +kernel
set_option maxRecDepth 4096 in
private theorem c39 : (search [(x36.prod, 4832, succProd x36, [], q36), (x38.prod, 1895, succProd x38, [], q38)] 78 948 1 948 [] q39 (succProd x39) x39.prod none h39).isSome = true := by
  decide +kernel
set_option maxRecDepth 4096 in
private theorem c40 : (search [(x34.prod, 2987, succProd x34, [], q34), (x39.prod, 948, succProd x39, [], q39)] 78 419 1 419 [547] q40 (succProd x40) x40.prod none h40).isSome = true := by
  decide +kernel
set_option maxRecDepth 4096 in
private theorem c41 : (search [] 70 349533 1 349533 [] q41 (succProd x41) x41.prod none h41).isSome = true := by
  decide +kernel
set_option maxRecDepth 4096 in
private theorem c42 : (search [(x41.prod, 349533, succProd x41, [], q41)] 64 15424 1 15424 [] q42 (succProd x42) x42.prod none h42).isSome = true := by
  decide +kernel
set_option maxRecDepth 4096 in
private theorem c43 : (search [] 68 3062 1 3062 [] q43 (succProd x43) x43.prod none h43).isSome = true := by
  decide +kernel
set_option maxRecDepth 4096 in
private theorem c44 : (search [] 72 3062 1 3062 [] q44 (succProd x44) x44.prod none h44).isSome = true := by
  decide +kernel
set_option maxRecDepth 4096 in
private theorem c45 : (search [(x40.prod, 419, succProd x40, [547], q40), (x42.prod, 15424, succProd x42, [], q42), (x43.prod, 3062, succProd x43, [], q43), (x44.prod, 3062, succProd x44, [], q44)] 85 128 1 128 [137, 257, 547] q45 (succProd x45) x45.prod none h45).isSome = true := by
  decide +kernel
set_option maxRecDepth 4096 in
private theorem c46 : (search [(x0.prod, 32, succProd x0, [43, 137, 257, 547], q0), (x28.prod, 38, succProd x28, [43, 137, 257, 547], q28), (x33.prod, 140, succProd x33, [257, 547], q33), (x45.prod, 128, succProd x45, [137, 257, 547], q45)] 87 8 1 8 [11, 23, 43, 137, 257, 547] q46 (succProd x46) x46.prod none h46).isSome = true := by
  decide +kernel
set_option maxRecDepth 4096 in
private theorem c47 : (search [(x46.prod, 8, succProd x46, [11, 23, 43, 137, 257, 547], q46)] 22 3 1 3 xRoot [] (succProd xRoot) xRoot.prod none h47).isSome = true := by
  decide +kernel

theorem root_false {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    ∀ X, Inv P X 3 xRoot [] (succProd xRoot) xRoot.prod → False := by
  have d0 : ∀ X, Inv P X 32 [43, 137, 257, 547] q0 (succProd x0) x0.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ c0
  have d1 : ∀ X, Inv P X 752 [] q1 (succProd x1) x1.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ c1
  have d2 : ∀ X, Inv P X 524288 [] q2 (succProd x2) x2.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ c2
  have d3 : ∀ X, Inv P X 18515 [] q3 (succProd x3) x3.prod → False :=
    chunk_sound C _ (fun Pi N S F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl⟩
      · exact d2
      ) _ _ _ _ _ _ _ c3
  have d4 : ∀ X, Inv P X 644 [] q4 (succProd x4) x4.prod → False :=
    chunk_sound C _ (fun Pi N S F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl⟩
      · exact d3
      ) _ _ _ _ _ _ _ c4
  have d5 : ∀ X, Inv P X 323125 [] q5 (succProd x5) x5.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ c5
  have d6 : ∀ X, Inv P X 24307 [] q6 (succProd x6) x6.prod → False :=
    chunk_sound C _ (fun Pi N S F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl⟩
      · exact d5
      ) _ _ _ _ _ _ _ c6
  have d7 : ∀ X, Inv P X 61900 [] q7 (succProd x7) x7.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ c7
  have d8 : ∀ X, Inv P X 15608 [] q8 (succProd x8) x8.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ c8
  have d9 : ∀ X, Inv P X 7937 [] q9 (succProd x9) x9.prod → False :=
    chunk_sound C _ (fun Pi N S F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩
      · exact d7
      · exact d8
      ) _ _ _ _ _ _ _ c9
  have d10 : ∀ X, Inv P X 1308 [] q10 (succProd x10) x10.prod → False :=
    chunk_sound C _ (fun Pi N S F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩
      · exact d6
      · exact d9
      ) _ _ _ _ _ _ _ c10
  have d11 : ∀ X, Inv P X 5158 [] q11 (succProd x11) x11.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ c11
  have d12 : ∀ X, Inv P X 297 [547] q12 (succProd x12) x12.prod → False :=
    chunk_sound C _ (fun Pi N S F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩
      · exact d10
      · exact d11
      ) _ _ _ _ _ _ _ c12
  have d13 : ∀ X, Inv P X 1048448 [] q13 (succProd x13) x13.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ c13
  have d14 : ∀ X, Inv P X 83046 [] q14 (succProd x14) x14.prod → False :=
    chunk_sound C _ (fun Pi N S F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl⟩
      · exact d13
      ) _ _ _ _ _ _ _ c14
  have d15 : ∀ X, Inv P X 6122 [] q15 (succProd x15) x15.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ c15
  have d16 : ∀ X, Inv P X 12242 [] q16 (succProd x16) x16.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ c16
  have d17 : ∀ X, Inv P X 3062 [] q17 (succProd x17) x17.prod → False :=
    chunk_sound C _ (fun Pi N S F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩
      · exact d15
      · exact d16
      ) _ _ _ _ _ _ _ c17
  have d18 : ∀ X, Inv P X 5460243 [] q18 (succProd x18) x18.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ c18
  have d19 : ∀ X, Inv P X 159574 [] q19 (succProd x19) x19.prod → False :=
    chunk_sound C _ (fun Pi N S F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl⟩
      · exact d18
      ) _ _ _ _ _ _ _ c19
  have d20 : ∀ X, Inv P X 131072 [] q20 (succProd x20) x20.prod → False :=
    chunk_sound C _ (fun Pi N S F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl⟩
      · exact d19
      ) _ _ _ _ _ _ _ c20
  have d21 : ∀ X, Inv P X 12250 [] q21 (succProd x21) x21.prod → False :=
    chunk_sound C _ (fun Pi N S F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl⟩
      · exact d20
      ) _ _ _ _ _ _ _ c21
  have d22 : ∀ X, Inv P X 3302 [] q22 (succProd x22) x22.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ c22
  have d23 : ∀ X, Inv P X 6144 [] q23 (succProd x23) x23.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ c23
  have d24 : ∀ X, Inv P X 1242 [] q24 (succProd x24) x24.prod → False :=
    chunk_sound C _ (fun Pi N S F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩
      · exact d21
      · exact d22
      · exact d23
      ) _ _ _ _ _ _ _ c24
  have d25 : ∀ X, Inv P X 1532 [] q25 (succProd x25) x25.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ c25
  have d26 : ∀ X, Inv P X 384 [547] q26 (succProd x26) x26.prod → False :=
    chunk_sound C _ (fun Pi N S F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl⟩
      · exact d25
      ) _ _ _ _ _ _ _ c26
  have d27 : ∀ X, Inv P X 74 [137, 257, 547] q27 (succProd x27) x27.prod → False :=
    chunk_sound C _ (fun Pi N S F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩
      · exact d14
      · exact d17
      · exact d24
      · exact d26
      ) _ _ _ _ _ _ _ c27
  have d28 : ∀ X, Inv P X 38 [43, 137, 257, 547] q28 (succProd x28) x28.prod → False :=
    chunk_sound C _ (fun Pi N S F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩
      · exact d1
      · exact d4
      · exact d12
      · exact d27
      ) _ _ _ _ _ _ _ c28
  have d29 : ∀ X, Inv P X 4832 [] q29 (succProd x29) x29.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ c29
  have d30 : ∀ X, Inv P X 488 [547] q30 (succProd x30) x30.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ c30
  have d31 : ∀ X, Inv P X 52515 [] q31 (succProd x31) x31.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ c31
  have d32 : ∀ X, Inv P X 752 [] q32 (succProd x32) x32.prod → False :=
    chunk_sound C _ (fun Pi N S F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl⟩
      · exact d31
      ) _ _ _ _ _ _ _ c32
  have d33 : ∀ X, Inv P X 140 [257, 547] q33 (succProd x33) x33.prod → False :=
    chunk_sound C _ (fun Pi N S F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩
      · exact d29
      · exact d30
      · exact d32
      ) _ _ _ _ _ _ _ c33
  have d34 : ∀ X, Inv P X 2987 [] q34 (succProd x34) x34.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ c34
  have d35 : ∀ X, Inv P X 92133 [] q35 (succProd x35) x35.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ c35
  have d36 : ∀ X, Inv P X 4832 [] q36 (succProd x36) x36.prod → False :=
    chunk_sound C _ (fun Pi N S F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl⟩
      · exact d35
      ) _ _ _ _ _ _ _ c36
  have d37 : ∀ X, Inv P X 4832 [] q37 (succProd x37) x37.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ c37
  have d38 : ∀ X, Inv P X 1895 [] q38 (succProd x38) x38.prod → False :=
    chunk_sound C _ (fun Pi N S F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl⟩
      · exact d37
      ) _ _ _ _ _ _ _ c38
  have d39 : ∀ X, Inv P X 948 [] q39 (succProd x39) x39.prod → False :=
    chunk_sound C _ (fun Pi N S F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩
      · exact d36
      · exact d38
      ) _ _ _ _ _ _ _ c39
  have d40 : ∀ X, Inv P X 419 [547] q40 (succProd x40) x40.prod → False :=
    chunk_sound C _ (fun Pi N S F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩
      · exact d34
      · exact d39
      ) _ _ _ _ _ _ _ c40
  have d41 : ∀ X, Inv P X 349533 [] q41 (succProd x41) x41.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ c41
  have d42 : ∀ X, Inv P X 15424 [] q42 (succProd x42) x42.prod → False :=
    chunk_sound C _ (fun Pi N S F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl⟩
      · exact d41
      ) _ _ _ _ _ _ _ c42
  have d43 : ∀ X, Inv P X 3062 [] q43 (succProd x43) x43.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ c43
  have d44 : ∀ X, Inv P X 3062 [] q44 (succProd x44) x44.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ c44
  have d45 : ∀ X, Inv P X 128 [137, 257, 547] q45 (succProd x45) x45.prod → False :=
    chunk_sound C _ (fun Pi N S F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩
      · exact d40
      · exact d42
      · exact d43
      · exact d44
      ) _ _ _ _ _ _ _ c45
  have d46 : ∀ X, Inv P X 8 [11, 23, 43, 137, 257, 547] q46 (succProd x46) x46.prod → False :=
    chunk_sound C _ (fun Pi N S F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩
      · exact d0
      · exact d28
      · exact d33
      · exact d45
      ) _ _ _ _ _ _ _ c46
  have d47 : ∀ X, Inv P X 3 xRoot [] (succProd xRoot) xRoot.prod → False :=
    chunk_sound C _ (fun Pi N S F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl⟩
      · exact d46
      ) _ _ _ _ _ _ _ c47
  exact d47

-- Section 9. The step.

theorem dvd257 {m : ℕ} (hm : m % 16 = 8) : 257 ∣ 2 ^ m + 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = 8 * k := ⟨m / 8, by omega⟩
  have h := Odd.nat_add_dvd_pow_add_pow 256 1 (n := k) (Nat.odd_iff.mpr (by omega))
  rw [one_pow] at h
  have e : (256 : ℕ) = 2 ^ 8 := by norm_num
  rw [e, ← pow_mul] at h
  exact h

theorem step_proof : ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) → n.factorization 3 = 7 → padicValNat 2 n % 16 = 8 → padicValNat 2 n ≤ A := by
  refine ⟨63, fun n h hS he hcls => ?_⟩
  by_contra hlt
  have hm : 64 ≤ padicValNat 2 n := by omega
  have hn0 : n ≠ 0 := h.2.ne'
  have hs : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hpos := hrp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have : ¬ 2 ≤ n.factorization r := fun he' =>
      hr3 ((hS r).mp ⟨hrp, hr2, (hrp.pow_dvd_iff_le_factorization hn0).mpr he'⟩)
    omega
  have hzn : 3 ∣ n := Nat.dvd_of_factorization_pos (by rw [he]; norm_num)
  have hzpf : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num, hzn, h.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h hzpf (by norm_num) hs
  rw [Nat.factorization_def n Nat.prime_two, he] at E
  have h3P : 3 ∉ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) :=
    fun h => (Finset.mem_filter.mp h).2 (Finset.mem_singleton_self 3)
  generalize (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) = P at hP E h3P
  generalize padicValNat 2 n = m at E hm hcls
  have hn3 : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, -, S6, S7, S8⟩ :=
    facts hP (prime_dvd_prime_pow (z := 3) (e := 7) (by norm_num)) E
  have hqm : 257 ∣ 2 ^ m + 1 := dvd257 hcls
  have hKd : 547 ∣ 1 + 3 ^ 7 := by norm_num
  have h547P := S7 547 (by norm_num) (by norm_num) (hn3 (by norm_num)) hKd
  have h137P := S1 137 (by norm_num) (by norm_num) (hn3 (by norm_num)) 547 h547P (by norm_num)
  have h23P := S1 23 (by norm_num) (by norm_num) (hn3 (by norm_num)) 137 h137P (by norm_num)
  have h257P := S2 257 (by norm_num) (by norm_num) (hn3 (by norm_num)) hqm
  have h43P := S1 43 (by norm_num) (by norm_num) (hn3 (by norm_num)) 257 h257P (by norm_num)
  have h11P := S1 11 (by norm_num) (by norm_num) (hn3 (by norm_num)) 43 h43P (by norm_num)
  have hled : ¬ 3 ^ 8 ∣ ∏ p ∈ P, (p + 1) := fun hd => by
    have h1 : 3 ^ 7 * 3 ∣ (2 ^ m + 1) * (1 + 3 ^ 7) * ∏ p ∈ P, (p + 1) := by
      have e8 : (3 : ℕ) ^ 7 * 3 = 3 ^ 8 := by norm_num
      rw [e8]; exact Dvd.dvd.mul_left hd _
    rw [E] at h1
    have h2 : 3 ^ 7 * 3 ∣ 3 ^ 7 * (2 ^ (m + 1) * ∏ p ∈ P, p) := by
      have e : 3 ^ 7 * (2 ^ (m + 1) * ∏ p ∈ P, p) = 2 ^ (m + 1) * 3 ^ 7 * ∏ p ∈ P, p := by ring
      rw [e]; exact h1
    have h3 : 3 ∣ 2 ^ (m + 1) * ∏ p ∈ P, p := Nat.dvd_of_mul_dvd_mul_left (by norm_num) h2
    rcases (Nat.Prime.dvd_mul (by norm_num)).mp h3 with h4 | h4
    · have h5 := (Nat.prime_dvd_prime_iff_eq (by norm_num) Nat.prime_two).mp
        (Nat.Prime.dvd_of_dvd_pow (by norm_num) h4)
      exact absurd h5 (by norm_num)
    · obtain ⟨p, hp, hpd⟩ := (Prime.dvd_finsetProd_iff (Nat.Prime.prime (by norm_num)) _).mp h4
      have h5 := (Nat.prime_dvd_prime_iff_eq (by norm_num) (hP p hp).1).mp hpd
      exact h3P (h5 ▸ hp)
  have e1 : (1 + 3 ^ 7 : ℕ) = 2188 := by norm_num
  have e2 : (3 ^ 7 : ℕ) = 2187 := by norm_num
  have C : Ctx P m :=
    { hP := hP
      hz := h3P
      E := by rw [e1, e2] at E; exact E
      s1 := fun c hc hc2 hcz p hp hd => S1 c hc hc2 (hn3 hcz) p hp hd
      s3 := fun c hc hc2 hcz p hp p' hp' hd hd' => S3 c hc hc2 (hn3 hcz) p hp p' hp' hd hd'
      s6 := fun c hc hc2 hcz p hp => S6 c hc hc2 (hn3 hcz) p hp
      hc547 := S8 547 (by norm_num) (by norm_num) (hn3 (by norm_num)) hKd
      hc257 := S4 257 (by norm_num) (by norm_num) (hn3 (by norm_num)) hqm
      led := hled
      hm := hm }
  refine root_false C xRoot (inv_root (fun x hx => ?_) (by decide) (by decide) (fun p hp hp3 => ?_))
  · simp only [xRoot, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  · have hpp := (hP p hp).1
    have hp2 := (hP p hp).2
    interval_cases p <;> first | exact absurd rfl hp2 | exact absurd hpp (by norm_num)

end OMA.P_Erdos1052_z3_e7_r3_h3

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R2_H3_R1_H2_R1_H2_R41.H4 := by
  obtain ⟨A, hA⟩ := OMA.P_Erdos1052_z3_e7_r3_h3.step_proof
  refine ⟨A, ?_⟩
  intro n h _ _ hS he hm
  repeat intro
  exact hA n h hS he hm
