import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R2_H2_R1

/-!
Proof of `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R2.H2.R1.H2`:
no unitary perfect number has unique odd prime square factor `3`, `v_3(n) = 7`, and
`padicValNat 2 n % 8 = 4` with `padicValNat 2 n >= 262` (in the form of the step: the equation for `a` and the
set `P` of simple odd primes, with `17` and `547` dividing no `p + 1`).

Credit: the search, its soundness proof and the chunked certificate format are those of the merged proof of the
sibling step `...R2.H2.R1.H4` (itself adapted from the merged proof of `...R1.H2.R1.H2.R3.H3`), building on the
window search of @aroth01. This file changes only: the closed prime `257` becomes `17` (`17 | 2 ^ a + 1` since
`a = 4 mod 8`; `isClosed`, `Ctx.hc17`, `isClosed_false`), the compositeness oracle `comp` additionally runs
Fermat's test to the base 3 below `2 ^ 128` (the divisor oracle alone lets large composites through in this
case, and the search then never closes), and a new certificate: the root list, the chunk states and the decision
bitstreams in Section 8 were recomputed by a script (nothing about them is trusted). The step and its reduction
are by @cole-dexter, @adammcarter, @CelestiaDominance, @AllInStride and @ChristFollower873461.

`547 | 1 + 3 ^ 7` (forcing `137`, `23`) and `17 | 2 ^ a + 1` are closed simple primes of `n`, leaving zero open
primes at the root. The kernel-checked refutation uses jump-floor advancement, an exact Mersenne-prime tail
bound below `2 ^ 61 - 1`, per-open-prime subset-product least-child bounds, the compositeness oracle, and an
untrusted per-chunk decision bitstream.
-/

namespace OMA.P_Erdos1052_W2_H2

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

def compG (v : ℕ) : Bool :=
  let g := Nat.gcd v ALL_PRIMES
  cond (Nat.blt 1 g) (cond (Nat.blt g v) true (compCol v)) false

/-- `powMod v f b e` is `b ^ e % v` when `e < 256 ^ f` (eight bits of the exponent at a time). -/
def powMod (v : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => Nat.mod 1 v
  | Nat.succ f, b, e => Nat.mod (Nat.mul (Nat.pow (powMod v f b (Nat.div e 256)) 256) (Nat.pow b (Nat.mod e 256))) v

/-- A certificate that `v` is not prime: a proper divisor from the prime tables, or (below `BIG`) the failure of
Fermat's test to the base 3. -/
def comp (v : ℕ) : Bool :=
  or (compG v) (and (Nat.blt 3 v) (and (Nat.blt v BIG) (not (Nat.beq (powMod v 16 3 (Nat.sub v 1)) 1))))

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

def isClosed (y : ℕ) : Bool := or (Nat.beq y 547) (Nat.beq y 17)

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

theorem not_compG {p : ℕ} (hp : p.Prime) : compG p = false := by
  unfold compG
  dsimp only
  rcases (Nat.dvd_prime hp).mp (Nat.gcd_dvd_left p ALL_PRIMES) with h | h
  · rw [h]; rfl
  · rw [h, blt_false.mpr le_rfl, cond_false]
    cases Nat.blt 1 p
    · rfl
    · unfold compCol
      dsimp only
      simp only [not_proper_gcd hp, cond_false, cond_true]

theorem powMod_eq (v : ℕ) : ∀ (f b e : ℕ), e < 256 ^ f → powMod v f b e = b ^ e % v
  | 0, b, e, h => by
    have he : e = 0 := by
      rw [pow_zero] at h
      omega
    rw [he, pow_zero]
    rfl
  | f + 1, b, e, h => by
    have hlt : e / 256 < 256 ^ f := by
      rw [pow_succ] at h
      omega
    show (powMod v f b (e / 256)) ^ 256 * b ^ (e % 256) % v = _
    rw [powMod_eq v f b (e / 256) hlt]
    conv_rhs => rw [← Nat.div_add_mod e 256, pow_add, pow_mul']
    rw [Nat.mul_mod, ← Nat.pow_mod, ← Nat.mul_mod]

theorem not_comp {p : ℕ} (hp : p.Prime) : comp p = false := by
  unfold comp
  rw [not_compG hp, Bool.false_or]
  by_cases h3 : 3 < p
  · by_cases hB : p < BIG
    · have hcop : Nat.Coprime 3 p := (Nat.coprime_primes Nat.prime_three hp).mpr (by omega)
      have h := Nat.ModEq.pow_totient hcop
      rw [Nat.totient_prime hp] at h
      have h1 : 3 ^ (p - 1) % p = 1 := by
        have h2 : 3 ^ (p - 1) % p = 1 % p := h
        rw [Nat.mod_eq_of_lt (by omega : 1 < p)] at h2
        exact h2
      have hfu : p - 1 < 256 ^ 16 := by
        have hB' : BIG = 256 ^ 16 := by norm_num [BIG]
        omega
      have e : powMod p 16 3 (Nat.sub p 1) = 1 := by
        rw [show Nat.sub p 1 = p - 1 from rfl, powMod_eq p 16 3 (p - 1) hfu, h1]
      rw [e]
      simp
    · have hb : Nat.blt p BIG = false := blt_false.mpr (by omega)
      rw [hb]
      simp
  · have hb : Nat.blt 3 p = false := blt_false.mpr (by omega)
    rw [hb]
    simp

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
  hc17 : ∀ p ∈ P, ¬ 17 ∣ p + 1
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

theorem isClosed_false {c : ℕ} : isClosed c = false ↔ c ≠ 547 ∧ c ≠ 17 := by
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
    refine mem_opens_iff.mpr ⟨hcX, isClosed_false.mpr ⟨fun e => C.hc547 p hp (e ▸ hcp), fun e => C.hc17 p hp (e ▸ hcp)⟩, fun x hx hcx => ?_⟩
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
        isClosed_false.mpr ⟨fun h => C.hc547 q hq (h ▸ hp'q), fun h => C.hc17 q hq (h ▸ hp'q)⟩,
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
        isClosed_false.mpr ⟨fun e => C.hc547 q hqP (e ▸ (hg q).1), fun e => C.hc17 q hqP (e ▸ (hg q).1)⟩,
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

-- Section 8. The search chunks (written by a script; each `c` theorem is one kernel evaluation).

def xRoot : List ℕ := [17, 23, 137, 547]
def x0 : List ℕ := [43, 31, 19, 13, 11, 7, 5, 17, 23, 137, 547]
def q0 : List (ℕ × ℕ) := [(43, 32), (31, 16), (19, 16), (13, 8)]
def h0 : ℕ := 0xb444904903062c836cc14d7400e87686c90bdf0007eda00f5d6cd000adf0cf9ba1d57c0006cd03aa7b5d01c367a1f5b40b54168d2d01d000e99dd15d00ebff680b540e74003aa745a3bc57405b5d015f14574382ba016d168e85eae83a16574000a3d050005d05d2f8374eadb7800001b340b40014d74000d168ba04b0e9741d342d00009215960d0193a75681d5001d66803a7cb5f017803342874ae87400028197c005b0a49048915ab00db3400a5874e8b68a016b4565743e0745ef8756805006a9a1eda03a7400cd0756f0000c920a1a3740dd0e8eab7401f7002d6df002be38034e9a6f80005a5805741a0e9da03e16d0143a6db0076da002ba1d5a3e3a00756ba5002f501d5bcf805e3a00e1f01d340e6d8386e80b374002da00b3a74f800159a0d1d2b65800014ba0d56eba006eba02baaeba02bae68000006486d4c58b37405af8002b16a2ba1be02ba0746ce85346e805eae8140367c3da75680074016a9d2f1ba16aba0005815b334016574d015d5740b5f8747aa00017ad740168b4e9d3a2ba3be001d3d743aa00e874b45a0b5540074b5d0ea8b554000ae815d2d7400006c58d1a6e8005743aeeb2e8001b740f5da0b5d028074b6f16daf80e9da001405b56aba53415f0fa81d5bfa8b402fb68076e8014007007685e3d6e803fef8755f0015d01f5ae805ae82ba1d50000ea95d03a5b68015d7a15403aaeda002da1f02da1d02d3af42800000b5f007c7cb6d02baae8b78b4007680e800dde01d1f2ba3a1d3a1400382fa6877c00af8ae850ae87c00e8f95d2bee001ded700006ea97400a34b43a5a0d2dae800037c7ae85ae8002f16f01c06cb01a5768b6f1d0140574eadeee80faa801c0001ed140574341a3c001b3161a9130959958a22ca143e5a6d602bebfde0b4b540033415d0e0002b63a002dac12a3ab40140e9f0e6e8033400b582dae81d5b6d34e85000380024d4c4374d740014e81d3a00dba072e83a00e8e9dd0a0064442cd4b14d053401bab5d0005934004d0f2d7c00029aa0dba009602cd00342c3742be2ba1d500058ae803e0e988d8aac52dbc02da28f87c68143a005a34e1d01a374000c9131695d3ab69d5a68000076ba002d6dd005743a0eaba05b5f00e1ba016a8b56b8006d9d00aa0acba014d53c1a600334740016574e8b740a0374f68e800034741cf06800
def x1 : List ℕ := [151, 61, 31, 19, 13, 11, 7, 5, 17, 23, 137, 547]
def q1 : List (ℕ × ℕ) := [(151, 128), (61, 32), (13, 8), (11, 8)]
def h1 : ℕ := 0x915160da618ba0a68b56d8006f800d86cb0cd0cd0d9a01d0002b52da680755b3400f8014562e81f52582db40ae8017badd000374034ae95ba06e8aeabb680000052e80fb6e800000be03b6b7400197402e80013436e80ecd01d3a5e0334074e8c960e97407554014d1f28002d19a37c03a7c281c5a3d1f51d3a16aba0286dd1d0000700eb8d0003663a2c3aa6807404b14d0eaa802cd014b374057c56c3a1a1a2b7c01dd740001d2be0387400af8acb0169b401663663a55168a0754a68ae80dba03a0050da8075456cc1d529210d8d6ab0a02d2b6168740b4e8143a0059ad01663a590049035812ad400e81f29741d741403eeadae9680007001b1ba296c1ba66800000b601be1ba1d1ab4ba0000034e59d5668e80001d35d0016f814d0e03a4d059ba00068d2d74057400d28347c51405acd03a3aa016ba05e1d2d000b403b42d6e803b6dc04d701eaba06f87dd00b6994dd015d141ca078e8550dd15dc06cd82ad6a1f00db06580501596d035b000918b0b5871d3e0e8e8e807540b5ba00dd000b1b2c039d1d1f28f9c01f83b668005ae85aeba001da003a574000dd074007a0058cb050d8e8fad76800346e83f5983740eaa8eadbc01ba0ae80ae8503800324480b11aae8196001a63542b6c0db14b500c9a01d52e802f8aeb80016c56d40ada86cfaada680001743668b69a0000dd0b6ba005b5ba001d534c6983e3e000575781d32c1ed2ba00e5afc0e800e9b0e06ead74003a740756be1d3ab40eabab682da28ae8a00e8005aea9a02ce800000029d336803ef9d16d0e800036599a002582c24c74159a019740eba0eedae8003b5d01d400ba75402e8574b4d000282ba0005d04d1be05d0ae9d2da000002bdb4d0a3802ba6ae8025859405b56a9a00a681f29a1d2d000ed0dba1d00ac7d86d681d1e3d000ae83aadd0dd3be000056e81f118dab0acabce802d740b5d057457474ae80755d01d2d1407c74002daa03a007ed02dead7a8af8002b61d0f9f072f5001f36361d1a00dd005bc280746821d15d00005656453670e1b7400ac6e856dd000cb01d56598603abdd75d002f0007dd77c00e05a15b43abc15b074add0b414032c01d1a1a91a96b14af40e83a74074dba00056cb43e505a0b579d3db683f002dbc05000d6dd00282b3403ae8a2802c1ba01d2b6e81d000
def x2 : List ℕ := [61, 31, 19, 13, 11, 7, 5, 17, 23, 137, 547]
def q2 : List (ℕ × ℕ) := [(61, 32), (19, 16), (13, 8), (11, 8)]
def h2 : ℕ := 0x192194996186c920014b3a740ed86cd4b34d37400014b2dd000fb7c3ab5ba740beba0af80002f0e969ae800dae805bc756da000bc00575d0280000029aacd756ba0002ce99a0e9f3b6e803800ae8d37c00b6b34003a1a3c065ba01ed34001416965778002ba036dd017deeeb740d16ba1d500000015f5a16a9b7406e8a281ba1c1a05a50001ae80cd0a595ba02be15f0aef03a0005ae80dd03aa00a79d5b40178e974016680dd39d00e9c014ba0e9a0eaf0007fdaeabe57429a0e9da00007400070e9a3e00dad075341d00005b42ba01d1ba2daaed7c00005b55b60ae8a0076ba00007d40093406eada5d00fdd05f78b68b56ba0002ba01ba01dd07475401401f01d002be0ea85d340058eabae8000f2b6581416d0ea95baa1ba00b4b5866801aae8005af83a0beb740015ab2f00e9a00b46681f1d0e8bceadb780005ae8e9c01c6e83a6dd01d5eb54005ab45a00b5d000002b74057c0e5b5de0000bd86c6580ba0dd0006d7816741c56c3a15ba1450e9596038296a00d9944904ab340e806ebe0019add001eba0075856668356b74002b74002dbceaba0000f3db40075d02d74002c756fb40029a05641a1d0b4a7b43a0d8e8e803a71ed0c9b03a668003a3a1ed0774a003d740016d51d1f01d3e1e9a003341e83434002b63a00017d0ef00ba0a7403c75402f36b41d55afc036e80065d81d5868014d95d5550eba00346dab00dd5e03a345eae87f68e9f000afbd74003a000000d2b7405f15d5001d3a75ce80574e2dbfad00005343407c1c141741b3456e800aeaf01d5601d5740e032430b169f1745a00dd340069c00e019a15f1d574ba0005aef00bc5fdf0ea80015d02b7414de0ed740b4d8002faf815d07474b5f0747401d00380e000a683b4140574eabe003e016b2c76e8068f683a6eba003b7405757d740ae83741d00003e0037c57c3ae85e37400e8f80006d474ba0296e80eb3405ebc0004b60374af800d1d29a5ae8002f0000da16d741e817abe5b681d0002d743aa01ba15d0fc5e02d160b4d03dbc000746e8740340005ae812c1d1d52780754b74000028002cb0324b34000069d0d3747ddc00755960e0a5d000732c658336800e9740192c0cd15d15d0e9d2b74000068e8696ba000e8695f3aa001a5ae857400756b7400038057c38001bacd000ea9a00e800
def x3 : List ℕ := [61, 31, 19, 13, 11, 7, 5, 17, 23, 137, 547]
def q3 : List (ℕ × ℕ) := [(61, 32), (19, 16), (13, 8), (11, 8)]
def h3 : ℕ := 0x1e16360364b6680005d03434ae857400ea9668014d740174505d1540bd9a1ba1f7ea003a03ab7815b2ba143a5a00000161a0cba0174dba2f6cb0e8000003a26806848b0b2c0001a158c9c93340350df500bad9a0000f38092d014960003a3a05b0ca5d00acd1dd7c00cd0355ba6800000174b5f0001a52c6075eda0aed7c00a68037c015960aa1d0034ae8286ca656e815d017429a1be1bac06eba016dee9d374007474ae8001f574000000e8dd14da0eba000b4ba00b740ae96ba003a016da2ba2d74057c2da2d057428015f0668503e500add14505e3a781dd5017bb6a801db78050ef0f5f00001d1d16b2e8003a6cd01ba0ead74dd00000a6e866800b4fba03a057414178dd1b1f01401241951b3321d1a005257476eba00056d6ba07401d63d57c5af80bcf7800fad740000fd6e8019a2b7c03a6dd00774ae85b57ad02da15c3a002d05a687acd005aeade0b78b69540000b782ba0002faeb8d968ae80f41d3a74b7857c15ba0b578142803652da00b5ce03d5b41d15da00003b5928741d3a2c74ea83ea001250d000162d5a52c0154b0003bef00ee95d16aba15f03a7780e0001c3ae6680740004f0eab7c0df1fd000adbe01b740ead5a0ae803742d7405a006f076b055a75b6802ba0016d5ae80ea805aa03a0141af81d743a74700dd3aa06e805743ba82d745a75d00b40374e817ad56e82800dd05a001b1d29a00b5b0daad75a00b685aa5a7c3a0ae86e83b7c01f516d074afc16d74f8037400adba0a2bae8005bc0014b1d0e9b7401d2b5e76e814000ae9d02de007347782f57780595d0e802db40dad000ee9d502f003fb43401d2d2ad05a7743a28a0aef7c0280ad46c6ca06995d0eabe003e74e1c0d88ddf06a0e968bddeba074b5d1eda0016ba001a3ae8f6d000b5d000515d0dd016d03a75007b540b42c732e5e5aae801ba0e8015dab607b42d3a7400e85742d0e8145b43802cb40929a03a347c0a0e4c2c3da28d280e2d6178acde001ba01d0add0000ddf6800e81b32c0e8bdeba280ea8a59c1d1a02d34a5ba00dbc15ba0fc57c1c00000acd01ce8029a03ac2996000
def x4 : List ℕ := [991, 607, 383, 127, 103, 31, 19, 13, 11, 7, 5, 17, 23, 137, 547]
def q4 : List (ℕ × ℕ) := [(991, 512), (607, 512), (383, 256), (127, 64), (103, 64), (11, 8)]
def h4 : ℕ := 0xbdb3d178192aba6807c1da1d1f15f15ba056cb45bc03db40003ab6da2b74000005bceadbcfe8001405bc178e955d01d28e000dd1e9a1f5af8e8005af850052e801d005a778a3a7edba002b778003d74005740e9a01a3e3aae80af85eeafeea800000f5687d6ba029ef05ae829a15d0e9d0003eae97dbc00166e80a01796f01780e0f96d74001b662ba05653aa5742dae000ea9c1eba075ae87400002ba29785343a7c4d15ba0003a754ba002b7c0eabe1d5745aef8002daf80ae8755b74003a3a71c1eba0f96800077ef015d2b34003a3a57b5457402fb680756d1680757ababc2f5a168002de17b95d0f682b2d074e8a5a5bc005af6f02805a3a0bcf6f00e805a3a0bcf6d00e8005e1da00bdd1ed0b4e8e800f783a742802ba1eba00e9d0b59b0a070005bc2ba179d03fb4d9e80774e2f5f43a00015d0b6d367a0017d0b55d0b56ad00e9d400074e01dabd6bba000dba05b469d0ae800e68bc17d747016da06c159d0b782d1a500755d505740754b68a2d5140574015d0b4017abe05be817bba1d16d0a7c007a76e80ae87e5b41f28f68001c5aa002f16ad57401d1d1782d5a7b78017802f5a1ed60ad8b56a805efc02f3a1682d5ae169d78b5ed140b5cb56870e945ab54282d501c05ee816969d1d02f05bc00b4e83a70bce80d9d5074e7547abc28f7852d02d014000aeba02d5b5d016d15d0e01ba1d5d5ae80001da0ed2d5a1d55b402d5574016ab668002d71695d15d0005a55e002b85b78bd6d7a282d2ada14d37400756da00000eb4abd6ba03a001d2b5bce80e02da1d169d3602ba3bd7400b578b4e807add005d076da00b6ba03aaf80b5d3a16a8074002b340b5d142da28075685ab4002d742f005a6ca740eead005a556cea01c2d2aba16ba002da3e1400000
def x5 : List ℕ := [524287, 131071, 8191, 6121, 3061, 1531, 1213, 607, 383, 127, 103, 31, 19, 13, 11, 7, 5, 17, 23, 137, 547]
def q5 : List (ℕ × ℕ) := [(524287, 262144), (131071, 65536), (8191, 4096), (6121, 4096), (1213, 1024), (127, 64), (103, 64), (31, 16), (11, 8)]
def h5 : ℕ := 0x74ccd586ad436aa6ac56639d53668002ba2ba1edae80169d0005ae874154b0ae87dc033407429a375400d06e802b74015d06e83d6e8017de7016a803ba7c0af838076c1d33a0747c0b6ba1d07400ebb1d28d0074dd001d5bc053e05b54505b41d02d3a7b6f16d0001ed5b415d03ab682da0005aa5e374179680757578750168e2f55e07474740bc03a742d0036725801a16baadd00002f5745bc01d2d1d5e005742d7c50747400b4eb6d7400169eb8ae8ae816d0b4502d015d14bed74002d7c2d5a00af8ae85a05aa002936e62b6a0ad9d00e83a360f815d156d05bc016d1785aad5680bc5a768b4d001edae8005e5bc16af0b5796da003d3a16b805f796d0001dd15d1d05743ab407405e5005742d16a9f02db405a2adf4b400075783e0bce8e8b6d07756d00005ea74741f2da007400e96ad7400a15b15b3605a5aae81df02da5a0b4b4716d15400e0a68145ab69c16d38b4eb4b68156f52de0003dbc1e8f40e03d6e81ba1d5a05aaa005550d8de856a28b4af81d3a0f6d005742d501ddd87468b7801f805656c7428ae877c1d017a9a1415d57c0069d00f6de0af8b5402da1d03aa005be81fa3d5eab4e82f3a001df03aaeba001edaab405754e82b52af700ea8b787c05f47ab56aba01c0ea82f5b4169ce06e8b6a82daa2850f5ed15c2d28b4a2bb8ae8aa2b199d3a0f42da0b58a3e1ed50abc000b5ceb8e742d5a28b4ea8b58e2aba2f143d6a2b35179680b5ddf15d5b680005743a075853aa6cbc5eae8af802ba1d3a002bab6bdb4500179b2abf5a140006e81a5740bce8e000d0e8aeba02db40e8001d00f4f457ab415f143a3a07ab6d50575c3aa756f05bc001d57c05b78a2f29d1f38bebe00b682d74005a02ba0e9682d005a35a51568e850b43bc3d0b780e8ae8f5d57c0000fb80b45ef4ae800b55d01edfc00037680dd0ead5aa0000b5a8745ee16b50e82ada1f16d5e00e82d51d16a8b55680af839d28074b6816ba2d5b7a80179d0016d17ad3a500b78e82da05b4501c715d07c5ae8b4f9780016aba15d00e074b6ba0050bd5d0fef52d3ab40bd6817800a15b3a8b4e55745740b4b5c16800da96d15d03ba02d5e2ba05abc16d5b402bfa0003a555b542d02d52b0e9f2d017d5016db6da00001eda15d0516ba0b578000b6ba00aab540b68562874bc71d02f1780565f45aae87057c0add30f69d28b400b68000
def x6 : List ℕ := [8191, 6121, 3061, 1531, 1213, 607, 383, 127, 103, 31, 19, 13, 11, 7, 5, 17, 23, 137, 547]
def q6 : List (ℕ × ℕ) := [(8191, 4096), (6121, 4096), (1213, 1024), (127, 64), (103, 64), (31, 16), (11, 8)]
def h6 : ℕ := 0x6b0ed0375f001da0add0cd005ab740fad74000649601d5ae8019230b1a06806d42fa7ca1b328d03a0000e9edaf800d9a07005adb057c00f58b6b057416b0eabbe1d00ead5a00196680bdd016be0768aa282d2ba6dd00515d17aaf534334000a755d00196004b05d00b2ba1d501a03a1a50e96d50571687c00b6b0e8169d33ba2874b4a00f5d16d016ad00b6ada3abc57c01d3d015801d75a85b4016d034f8003db45169d2f003a3a5aa2ba2ba1d0282ba2d6dd000b7800e95f0e805550e95d0f6d0e0ee805742d0168ea8e81d51d0740754a2ad52c0383dae82b7400b55d15d16d0e0b6a87f579ba0b68b56d017815d005a00056e816dbc0e9d5acd0000e9d57c001f3e74ead000e9d074ee8145745b40b415d07474002f3d5add01780b55d57401f00ed0aae83a7400f58bc2d7405ee2f7c038056e816ba05ea05b696801f1d0f6801d3a802f74e0be85af8006800dd0ed01d2da076803a3b40beba005741f805aa74347403a3b4005a680169dd52ba0ead03e5bc001b2b145a7740e81a5505e5b4005b6b068017806c85563a63da2bd3e741c17ad777a557a0a005b7bd1ba0ae8bc0016d770b4ebc07af941403743b40b4e85b400ad9d0575c0362aa1d2da1d00282cae875780f681d5d1ed02d1682de00ae8a7516d16d05ee7a3a5e03a0283aa3a7b40acd000aa74f82d7ae8016a802d5e5a283a154e8e8576816a8a00756bae1de016d3a00395d05656280052c32f3a2daccc0b5d002ba01696995dabd157806d4b687c1dcb4fc03629a0286c1eba0f4d057c3e74005add015d140747685bc01ba0074eaad85acae802d1f3fa0b405b5d000ace8f053ba5742d01c56b41d0eb682f2f2d016d0b6d05f400a1d57400af940e978b5d00b434a6e803ab7816d5074281d3f005a807b682f1ce9cae8af805b545740bcb545002ba15d0d05b6b802ba15d3402ba00f81ba1402b1d05e2ba1d7a0bc16d70b56871c5f5c000e02d55b42ba0574003ac1b120bf8032c01a3343aa00ae87ae80b6b805e7540adcb4e74cea83a3a003ab69c074746816ad000058b5d052f16ba055a000
def x7 : List ℕ := [607, 383, 127, 103, 31, 19, 13, 11, 7, 5, 17, 23, 137, 547]
def q7 : List (ℕ × ℕ) := [(607, 512), (383, 256), (127, 64), (103, 64), (31, 16), (11, 8)]
def h7 : ℕ := 0x6c961d1a5a80960b53675457400002d2d815b2d0e80d95d5d0e99a003a668015f034755d074005b680f8b5c0ae83741df0e85b45bc0680e95b3be003741d1d2de0017da0bcf6ba016af000074a037402da1f03a3ab5d003d7c07003742d743db41e802dbc00069ed7400ee969d700bd4de0b6db41680e05ad46d5680574c2fe05e2d740e0e9ea8b56d02d01c5b541c000015ad2d7c0e816da0e9d2bae8e8f8e9de000000002ca74b56abb400006e8a3a068ba05741b29a1c00d519acb000cba0769a00d5745ae815d06f8000074eb9ed15f006e86cd06cd0005e74ab4e8071405a56409601d1a29a16aba00052353e160e857400eb805af8d2b2f2f51680003743e3a016ba5343e34a0015960add016d14001491a95d1400e9578ba029ba1d3a0756da002bb40eba36580742d740b68a3864741d1d381f1d074ae816a8b541595d0003a743741baa00d9a0b5740000a1d5501741d0eba1d3a5e01b5a0b2ba001d53a5005757d00f9d05050e59786a740b1d3a0a740581a341d3e00ad83a2ba1d01f0e8e83be0f9d1d2801d36a2d32d1a0159a050dd0b405745b402d2aba2ba0af80ae81a5af8015f0bcdad074f6d003a7b6802ba0f8e807a0280e96d5000b78ae96d001d2d00365af86aba00f96d07a00a1b1a5bc01f2d00e95d50dd016d00000fd7401d516ac00e806d8f78075d000057439d72da169d5740074e8b68b6db4000756d76800fdfb680774b42d396d0ae8756f005742d70283deae80b6816d0b7bbab6800bc5bc5e0b68b4000e8e8d0ee8f680bc2d365178ae80b68b407b43e2f0005742f7c00178ae94d0ee801d2ba000b78b400015da0d9a0016db68ee85a3a7f68b400e9d0e87ee81c16a8000000074b681ef0bd6ba2de02d7415d5b416f71680000179f576f757400007745340001a1a3674e805b40d3e2df783a5b40e96d341dd5a03ab402d500e8000edfdf0b4d05e5741d00000000074ae81d06e8f80f94b3403ae81f00000
def x8 : List ℕ := [31, 19, 13, 11, 7, 5, 17, 23, 137, 547]
def q8 : List (ℕ × ℕ) := [(31, 16), (19, 16), (13, 8), (11, 8)]
def h8 : ℕ := 0x4888484c1a0b111b89129d142c0f1f0064d03f0eb7403e16add0574742e83ae85aa00be2816f0f55400efa0368005b783badf00a000ef3a6f80028003c0b13289119a01960d3add16de00000ba0362e864d0ed740000b68cb02c4960a4d0016ba007cdd0eda68017dbc03bae800006e974000f09ac0b6ba1ba001b74dd0077468e8500064e5bd34016f258000e9d3aae800d3a74cd000747559a002be3f5b402f015f0f8e8e803a3e56c15d0e800f96d0ae800f7dbc0002daea802ba3a5742db416d017b800a0ee95f0b7850168b6d07000b3407cbc5740366803a515d0a01d0d05ae8d9ed1540143a5b7801f0b68bcb78001d1d0b5d0e9c0000b6835681d025b0169cb6ba0000002cd01d3343aa00162644861d0ca24a4126c048ab3048d6b80a68355da1dee0005740e9974001f36e82be1d1db4d96802d742ba0db2c02f754db4000024cd0cb0502dd00d9ad2b56075ed015d00747455aab68387aa5a5a2bba50a0ab4a5a5b680af8d016d003a55ab680e1c77ee81dd0003a874a01dae0e803ef82d07457c00f6b029d7740ed8556bc2ba14e9680acd0002be0056576c3ad5a016d7400b4745a06940eb96b0a46acb43a00bef3a003ba51ed70eaabb40e805e0e94015d0e8e01d1683a15d0e8f78a00f85aae55e34565e515d00b6d00ae85bc2da280ae85747c000e9783d574285a29f7e015d05b416ada05a000b7b85f405ad8700001b42a80003a6cba002d35b340014b367800b660595ba0b6ba0005af874074cd8ea834f877c2dae8000e97db40003e3ab6f7002ba16a9ed7016a82da740074df014014b3403742dab5d000ae9c1a007dd01a7f6da05ae81d50015d001d8ebada001d2d7400e8e96958e85016da2d0bce8179d000b7806e81d5b4074f4ae81d0b547429d57405e0e80b545b41d0005a5a5005e5e700006cacd1dba001a3a3a7a0e34ee8050000eba0b5d0e002f279ba000d9d29a1780d0d0d001ed67402ba1edb5d000700e99d52f800eba503af834ed0003615d01d5aeaba00297415d28a007ae002ba3e01c960592280179f76cd0003a3afabaa03a754ba003abc3ae80755ba057c1df0002f00038006aba03a5d001d1d565800d05a3416f05acb0e00178aa90cab4c751d32da02c28b1ba075740550a743a077c0aac5740ae8057c77400740070
def x9 : List ℕ := [31, 19, 13, 11, 7, 5, 17, 23, 137, 547]
def q9 : List (ℕ × ℕ) := [(31, 16), (19, 16), (13, 8), (11, 8)]
def h9 : ℕ := 0x3a1a2b2b0e7cb4d00a00d51ba0ada97400ea9b5f6f80001d34057c00036d5d016f3a3d65974016bae801d3a74e82d501d006e802b75f00002f5f41f0e8dd06cd15da003a5b407407756ba01d5745b45740007acb00add6a9a00ee8e80a06d683a5000dd374000756fa2f00cd03a002f5715db5ba00001fd2f801786ba0574b55ba017b5159b969d1d5d005b43aaef5f03e2f00575457c75b45a282d3a5a074f5f005a2baa2aaba1d02800aeba016d15f02da3a55a0001d7c06695f001d2bafa0b6f28028acddea857455aa58740a074742d6ae8005ae000179b1b28b5f00742c6e8076b7400755405e0074e8a59a036d8074000754b5ba3aa00a00b1d163c034197c169a6801b1a3bc07d40e6834005743aa0b6a8029a14adaf3aa5d0002d76a82974005b0b5f1405be06ea807785550168ed50b79ba0af801ba1f7543a000d9a2836756af05b400dd576ba00701bc282bb41b660ad56d0e874074aa74f42a8005b598e95400bc7056ee56ce86e80367437c0ae9d02d3d1696ba000e943a00e873a0574bc003aaba6005ac51ba075d02d0e9a0e8ae85aa01da3a0015906485340ba00005ac3a668029b7c68032d88365540190f155d0e9ba07f6ba001d5756802dac0756f74e8000eabbc03d74140fad7400001aad9a00e074bcaea80fc3a016ba03a575d0eadae8000003b66ead000a01ba15d1a00a1f0a074acb0000961d668014b5a48aed2482c658755f000056dd00aebba7005343ba751680016b6dd000004d1db5d53400003a0009a0740005826812dd00000
def x10 : List ℕ := [131071, 8191, 991, 313, 157, 127, 79, 47, 43, 31, 13, 11, 7, 5, 17, 23, 137, 547]
def q10 : List (ℕ × ℕ) := [(131071, 65536), (8191, 4096), (991, 512), (313, 256), (127, 64), (47, 32), (43, 32), (13, 8)]
def h10 : ℕ := 0x52626ac4c535b43340db202b0eab5660a2ab0dd16b601d16d60a19a0b40dd15f015934056e8066800d9a2db40016256e81d5745743af5d1ba000016d74000d99b04a74eaba02b6add00159a01dd7ae801f02daf801d3a74ae8000a4db0c52bd661d535aa682f1c0dd056ad457473a2de1796aba6005a1d016f016dae800e81d5745e3a3a7c000296680af8bd78b78e802d6c07c1d002b374b6807405747540774be9d5ac0ebd74dd00002b60e83aae803aaea81d3e03a5757147bc3e7c029f0001d2d3d52f72f2d739d0ae95d016d00770e9c00e9d00ae870e8b69d00005aac333ae661d05a98ad4cb5d56ba028ed5d0e80acd5d0ae0af8e55b42f5e168eada05aa002d7438381ba0b6ba00acb54366806680f8754fd5c002b7400dd00b54e85a019e0bc0b6ba2d77c016f16f0ae85742ba2f3a505a74a2d000a0add05a015d0aeba000015ba05eee87403d75ef756ba00f96b8b543740000f968003dae803742be15f074b400515d0bedbc0b405bc280af800ad4cac5662ba294555633406815d03a032c0515f0b5d5af80001df19a1d3a001797ade0033402d5e1d3a5a01d3a3e02ba0dd05bc1e80a5e5b40acab5dd3e028e96802d5a2d3f7c0056a5740eada01a768077c0fbdb400b68b4505741d5a07b6800e9d0b680b540e9d15783a53402db4516d156ada1dc7c0f4140aed02a82ba5a0bc1d1d01407574036282de3e5e0053a07a687c017da6818015d1d5bc000f687429616be00e9cf06e870001e96b0e80d8b3a031a73ab5d140b5c0e815d0ae8507f6a815ada287b438fc168ad685b4b78a03ba02f002be2ba16815ba1e800b4a6e8a5ae807403ae57452ba2be02f55ab4016d2b7402d52f15d02da0e507b41d1a16f1680003be1ddf17a816ad0b68775d017db40703ba5a0a3de396b514bc016da1fa0169416d017ad00f6d001696d5a05a02da7cf80168ed740280197405745aee85a00e96f14500e8955d374534dd0003a0dd1ef3a0003aa3e2d1401fbaa0f5d0016a9cb45bc3a5bd4501d0fdd005bc1682dab40bc05e55e0b45ab402db6d740057428002f1d3b159d1f85a5e57c03aba280a0e0e03a7474b682d2d05ee02d65af54e1400e96b1b36a1a014005ae814ae87cb6801b614179d3803aeee3a16f0bc15d0a07546b7851d039ba02be1783a7428bed2ba00057439d0a1f00
def x11 : List ℕ := [1663, 313, 157, 127, 79, 47, 43, 31, 13, 11, 7, 5, 17, 23, 137, 547]
def q11 : List (ℕ × ℕ) := [(1663, 1024), (313, 256), (127, 64), (47, 32), (43, 32), (31, 16)]
def h11 : ℕ := 0x7a73b41343af5d7416be16ad0000006e8e8596ba005968e80e9ba0ae85ea00b4ea96aba0b40ae8501ef2d77403a5a1d3a1d5002baa05a3aabc005bc1a3a3a003a745f7dbc03a0703ffed05057402bd5380001d3405a583ad9b00a595be0a5f00006e816ccc1b6c30395a747e1d02b533a674581d5ac07eedd002b6c00565834df00340cd0ce9d1f3a3ab6d000074ae85eae800f9d73ab68002d7403a5e0eae0074ae85f681eda03a00000191640f85b43aab4563aa2da07cf801f1d3740696f05b4700563a650e98e8e8a2d7402d367416bd02d0f95dd501f381403aae8f5d01f0074574074e001d6e801d2ba02f2f1d0bca00ad4e34b6805a6ce82d7a05a28f5d00ae83740f685eeb5d417db5400728746e81d4001c2da1dd606cd8b41d0bcea85ae8a1d03a5143a3e0e803601da2ba7401b560dd0ad99b300e86e8b59f0064d0006b075b141dbe6680075d142b5aa74f82ba00f6a9d3e0bc15d156d0f85b41596947aae8bc17800e9d16d575b6f002f00b4a0002de741eba0e8e8eb602f7003e7b681d1ba0a382fae9ba0005ee80001ef7f40e96ba00179d0bdd86e8b5d02db785a03816be00000016b533437403a056e8b6ba00eebde0002f55b43e2ba0acaca2d3a3e29a0003af6d0a0056a6cb40f86cae5a55a7147b6d002d2db78005653fbc0e817d74e0a02be7003a772d745073a016f5002d1d0e85ac5b5405bc0e8d4bceed598ac14bd7aba00ae83403a7e2ada03da2dbc00a2ba1a9583a6e80afad028340b6be002d1405a3aa3d03a502f655742be17815f0b680b682ba056b4e0003742baa1c15d17838f56d60e7015d142d2817d2da1d00bdf3b5d0000001ba07d7d15d03655bc00b400
def x12 : List ℕ := [262111, 131071, 20023, 8191, 7933, 5503, 3967, 2503, 313, 157, 127, 79, 47, 43, 31, 13, 11, 7, 5, 17, 23, 137, 547]
def q12 : List (ℕ × ℕ) := [(262111, 131072), (131071, 65536), (20023, 16384), (7933, 4096), (5503, 4096), (127, 64), (47, 32), (13, 8)]
def h12 : ℕ := 0xe464823f63aa02b7c057c1236a05b41f1d06e815d03803b32c31eaab740c96002969b506b55d15d0145a5747ae803deb7801d7403a574a1d1f1cf8e81c05741d3fee85aa000ae9d1d2805e00e2b5aa28d95d0599a00b6aba00b79f3a3ab680000e85ee745743af6d001ba1d7a02de2f500741d2d57402de15d16ade0000e94e8b780f5d3ab7400003a5e7e016ba005bc280b5f851d2d741edb4003be2f3ba5b68007a00d2de0fad7400015b15d05aae8057c5e5e0707c3d2ba168b78003a75c1d2ba01df05b6816ba005b681796b83de17805b43da00bd5d0b6874e000747457c05e5bc5e7474003da05a05ee0bc74ae803de1780eade057400074bedb40075e805742ba017ad3a3a5ae0016da02de1d2da00e9c000d94d9b740068ae8ae8b5c001ebe05bd6adb400070eabaf6f0007b6ba3ab78000fc00bc07cfdba002ba0b68bd6a805742f0e801d5bc0ae8b5e82d3a5e0a02f02da2d3a02da0b687780002f3a74e05e00765862d33258096006366d431b1ba2ba02f7c0575eba0001a05ab453d7457c05745aae81680b69f001b5a16d05741d7179d0af805e0f6ba000754e8ee816817b801d2d7c1dd00756ba0074b78756ba005a7474e00006caaf85b5d0005745b4051df0b6d02ba17801a56c3ab401780b685b5c15d51d02a802f2d01e9d70ae82d77c0e9dbc00bd6f0071b1d0ee8756ba000b4e9d02db47474700075ff01f28b6a80756d07b45a005ea1d1d2ba074b6d017800b79d5a05bc281f2f700a783a1d05a7aa2da5e038a2d7a16d17db400f47c0034e5ae8002b6e80740bceae87001f1d02d3d074ae8b6f67c7c70000740f685b405a7402d39f1d1ed00ae85af9eba0003ba742da00b4dd0005e5e3f72d32b0d56b50b5a81bf51cea816da016bde00bc574000169d3877474bede000e96d15d03a001d2f0e850705be81696d7402f5aa016aaa9d7af0e39eaf75a0f68b45e2d29dd6f0077bc00f56aaba01d680b5c2d5169557bfae05aa557e7cf81f2ba00b4002d0e85b694000bc00
def x13 : List ℕ := [3967, 2503, 313, 157, 127, 79, 47, 43, 31, 13, 11, 7, 5, 17, 23, 137, 547]
def q13 : List (ℕ × ℕ) := [(3967, 2048), (2503, 2048), (127, 64), (47, 32), (43, 32), (13, 8)]
def h13 : ℕ := 0x15d740334b68074f5d015d66c0a5aa9b36c00064c837e2da416d201b0dd1dd574015d00dd16ba00edaf05ef80fef05745743ab78000169f0e8fdeba00bcc755d03179bde382f3ab6da002d5b5d005bef016d000e95db4015db5f38380b5d038074ae82be1d503ab5d005b4503aaae01789698bceadbc003a575d7000e95d03a6e803aaa0ae8bd5f16be1780072f2de2d7400fdc3a0aed05b782b74002fa0b6d03a0da8d8bce17bfebc05ef79f0055740f782d5b4016a8b5780ae8ae816800574bd40e9c5aa3dae02da2abf05ae814d02d1c001b17629b366801d72ac990103a436411a2658618074e83fafa80adb03a67c583d741569ba2d74015dae80000755de002d6e8074d9607579ba2bab7800002ba2d3414d15b1ed001cf0e9b2b036562b51f1d0e8002ba2d7415d1695d0bc003eff802c743a741d3ab5d0015d05b6af00003e7c2f5a74ae85ae005b680e05b40ae81c00003a56e80ae9a03baae807c6cf85e57438000d16da0ae9ba00e8f803a5743aa074b69d00ee80362fb6a8015d516be057407400169df03e55a052c1d2ba6a2f556158e9455aa016d57400b40179d3a178b414d03e2b1f1680e7c3ab6816a8074ae8000ae8507b6abe0074ae8b55ba0006c68adf0005f41b0e96ba006805774a002d7c02d3da38b683a05743da5aa0ae850168f81d357c14d03baf5f0003b401b0366c296b8169400b56d7401f02b65b5d1c0057c01f015d0ee857439d007578516a9f281d2ba7402d2da00b6802dae0bc55b6f05e7aa000ae9e81d06c3ba3e3a3a5b4000074f85b6816d00acb545a17968e03a5741d5b4140b6ade03fa1efe001682d5a1ed17bde003a742d37402da1eba0b68bc2d2d1c5005b41d2b31b14f9ddcf6d02f05e001d1a074b780ae8bd42d5a02ba1680756d03d7415d0fa803a741d002f2d5bc0b680e005acd4ee1d6f16b815d1d282d178e8e800b6da0016ba156d0000b5474aab5d0029d0e9d007405a743a9a2be01b619dba2862b2c0d59a03a5743a50141795d2db45a000dba056d83aa5b40e96f05e05ab6800febe0f802f003ab58002da2d6f802d3de1d3be140003a3a33456e8003a1a5b4179ba003a5e3da16d16af5e016a803a0169a00e0000
def x14 : List ℕ := [313, 157, 127, 79, 47, 43, 31, 13, 11, 7, 5, 17, 23, 137, 547]
def q14 : List (ℕ × ℕ) := [(313, 256), (127, 64), (47, 32), (43, 32), (31, 16), (13, 8)]
def h14 : ℕ := 0xae856c3ae5be0e95d179d2bab680000005aa5d0705ae8ecba000db7c06e8f5d36af807ae81474b457c51c5503341b600003a72e82d741ed75d00076b74015f0eba007cbcdd0ebfb68000756d05eae817800f9780005a4d075f001b34179ba1d703aaaea800f83d7c34b5d0000e8f8e80d9a01d5fc01f381f3a7fef2d505ae02de0b40000057c7cedd0500557c0f8dd0754aeaba00dd000003742974001d2f3c0e97401b616db405b5d003a74ead74001f766816b8005a74bc074eb4e8e807c5743db40e005a75a6ce81ab603616a960736af80ead3401d1d37403ab680e968b4000b4d00e9ba01d02da2d002d3743e01d57c074f4d01e9a0ef8b6874005ae82ba16de05b42d001f7e1fda02803aae82da2d01d3b875402de5aa02d7405ef42819a0e95d03ab6816d16bda00003da0343aae82de2f3a0000bed0bc756ba002ba515d0b40775682da28b5400169b1650b5d074a74000e01d19a19a0af8b6801dd0b474745643629a1ba002ad00b4002b64d005aed00e8dd15b60ad8ade802d3eb5ef0002be1785a75c5e741ba0ef805ee00ae85a2dbc05ae800ac03a5b6d01c0567545ae74ebc01ef000365d00bcd36c05ae801e95ad70b5c70d9d50a01d2b61d55a5a7415d003aae8b782ba51d5e5b6800280005aa2d74016d169d3e168016b0001eb615d1600e9680e9f15d1d5740017be1dd37401c032c36754056c5657a0acaf45bc52f0e9e8016bde05e0b5ad0a296a8fc1fb1ad0e29eb8bd403a3a001694d0159a037c3a3a5756f00000e8dd00e80016db69d3e0005d105e74e815d574038741960680d15ba0074e9f056c2ba07ce87002b1d0e81d7745a681dd0005aea80aea8280d30d2ba00e856c55ab55d003a0b4f857400140033580db503e5ac1eb74006d8b7aba0e8000b555f1787c74015f0b5d00be9f0a01ba0e9682da382de01f1400f467a00bdd1d2d7c005ae9ba0000b7a8000
def x15 : List ℕ := [79, 47, 43, 31, 13, 11, 7, 5, 17, 23, 137, 547]
def q15 : List (ℕ × ℕ) := [(79, 64), (47, 32), (43, 32), (31, 16), (13, 8)]
def h15 : ℕ := 0x32c5742c66cae80e80074b0b783240e94df00e95d0bca00015d17415d07658f80a2f3a574a0bd4156d7400a7401f501c695d07056393522598075885e44c88a60743a1d62f62a01f262da6a0a59a00be86d5d0f80003a626eb031a6568385a1b74006c8355a742f71d05b5d500bc1c74ae800ac685b43b401ce94503f6ca742da0e8e8755d03d00e8069eda000e1eada07a2f556c0a7a0ae80db0169d5e2816d1401dba76802dabed0e94003740f555d02d0280b262198b6283b532b0d8ac5665a745a06e81b2b1d00b4dd02f52d074745a5a740002c2ca0bddd9d0b4d8b4d016d516a8000a6ba00515abe03aa75e50374575ebaf5d0000e800574a5d000b57c01b61ba3a02d7c51e8003eb4ae87af81f1f705342da1d03a002ba0d9686e86a5e1ebaa1d0003ce87000b5f016be02d016f0ae8168d968517ba742d74000e00755695d143a3a05a000032c079d574076cb002a806ad0eabe0b4ba0297405d16f776ade0000001d2b6580178255464b0506d48d0a58a7d5ba000d1a1ed6e800e802ba56e816ba2f3aa00b4e9d000b5d7b40ae85343fa01c00064341b61d0d29d2de0b5d003815f016036e80fa80fd6da003ac36d960007474756b003d340075f00000ecc8e6b051dd6a07456d5476ad56874e8000b4a3481b404d02e800d616d3e2ba00258aeb80b5cf0e875c07aa74685341d000766cdd4d8d147ab681d00b78d169d3a16f05740002cb687474e8575ba0000361a5b5d1d5bc02ba068e803a0015d2d740ea80001eaba1960b6d1405acd074e9d5ffd05a0000028745835a2a9a0e9d159a000e80c994e99f03ab6de0007caae81ed7402b6168074bcb4e9d03daae803a5b416d17ada2805e5ea2da28b5401d6d0f85a3ab68005a5aaa2d550005b40d81781d334034b782d740a034ef6ba001dd00e0adbe00365a01d77d6f16f1400eebdb400755d16800746d7816ba07743f7c0f785e0169969d42d0e9d0b475ee6ab40b540756855500e940575401d33416be0bd68e9d057429f1d5a1c001f2d71785a000e9ef2f1c15f1d02d505a3a7c000fade03e3d015f05ac03a15d029aa3476d800b5d0074687457c5b436a5e005a552702800e99ba2874f682f15439d000
def x16 : List ℕ := [47, 43, 31, 13, 11, 7, 5, 17, 23, 137, 547]
def q16 : List (ℕ × ℕ) := [(47, 32), (43, 32), (31, 16), (13, 8), (5, 4)]
def h16 : ℕ := 0x33415b261dba29a8036c1b3add0d32e8000268006d69a574d0007159a0a6ba01d740e9df179f0003755d00cd0bce95d0074b5d149602ba5ae8005a3ab681ede5740fbdb402da1d000b78003ab7816f16d7405b545a0000015dae802ba5b40016ba2d75e01d550000a685741f1ba14d0e8e8e8e96d000bc5e0001f03be14ba000052e804b33405a68757f00007685ae8745e02d7452e801d39d2d2db6d0003d1d6e80574b68e8051eb60003e6ba05755d00e8ef0385000006e8b7b82de740a000196068741d366c0dab740052d8ea8075d0702fae803df015d16ad62baae95d5a0e800179b2ba03aa3a0b474e82ba15d02d5e0f402d505ae7a740e8ee8bd7db43a002d2f15d00069a8ea8742c3e0ae85b42be0fad005a680b5d05740003a715a8e83e3a074a0ecd0057405eb5d50b402db416f017d0e85a00b69f1f000e9d782d3405aa00ad4b5436652f7b6d05740003a7169d143a1a2ba00b54d005e16d0b4b5ddd16816a8003e169d178e0765340b4d014d0fc000179d5ae85743a74f6ba1d2d50000000141eda003a0ae8b54e8dd15be15d3a6e800000bed743a6e801dd16b7401f2d02b66800f9f0eb9c002d741ba16d74015d0000001d56c5a7eb5d56e80b6d05747b400b4a74006582d74074e805740001ba3a00d8e8f80b797c1dae2f73abef16800eb80003d75d007aae03816f1db7402b57c16ada056e80ae96a80a1d02d1d0e001b15d5a3a53e05742bb5ba000ae82d701c0002b0b6283a5345b4003a16007468b680a5831d19a06e82de1c296d40eba000d51d53263a270e81d5e0036d83216a1d0002b62f57400076832581d268024d15d34000d3d1f3aa0db34000f8f805a1a50005a16540dd73e05a6c74741eda03d74074ab4b5d015d0e9d28000006b7402d74074001ba0dbe2875ba00575474b4e80b7baa074dba00001d50a0b40dd5ae8015d2f1681d1f0e8006e8b5de2803a5d00a69c005673468a1b2c3a00068dd00ef075d0cd00b4037ede1c0000
def x17 : List ℕ := [1951, 1531, 631, 383, 127, 103, 79, 61, 43, 31, 13, 11, 7, 5, 17, 23, 137, 547]
def q17 : List (ℕ × ℕ) := [(1951, 1024), (1531, 1024), (631, 512), (127, 64), (103, 64), (43, 32)]
def h17 : ℕ := 0x2debc1f9ed342dbc002d7c29742bb6f001db40b6ada0ae8bd68eaf05e74b5c02ba16da03de15d0000002d740eaba05bc5745a5ee007bc2d5a5ae800169d00074755d016f0757fb6da00005a000005bc1695da006e96ba345b545aab4b6816da000bdc75c745a681df0e015d00754f7be00380000af80e95b6c01d5740ead169d3a003da1ef17ada1c03de2fa1cef16f3dae0bd6f000f687b5685a55a01c5a3a0002d7af803a5f5d0b5d0179f000178077c3a074aa0b545a02da1dcf6ada07416a9d5740b6875680b56da016f2fe05016de70000007c0007b4b56d6e81697de01d2f0eaf05a7ae80ae87c0eaf00b785a016da01d57400eade0b6f05b40000001d5741c5e774e05b45ae80000ba16d576800a6dad8003b5d00b6abe1be016d0b45bc2d7a0b6d0014016d5ae81d7400b685e3dae85eb55f00016d0b4b6817a9a1c2da68015d0aea8755ef0b4001ef70fbad2f38b5402d1f38b545bc7402be50003a57400380b55f0df00745a5b581d05ae82ba05743abc0ae8e8b5fde01c02f000e94f5d05e755d38015f07400bcbc3f5eb6ada0f42ba0016d16f5e1797af5b680056a5ee0f78af80f6a80af81d0742d74000b4b5680e9d0e85a743a05ab682dee1681fd145700b45ef6816ba16828ee945001780516f0b6d0074ae805e57400002deb4f96d5b5d0000b474bc17ade0005b4f95d5b5680005e5bd6bfbc002d5a3d005742d075eda1d574000756d0005742d0b47681695d2805ae80f968015b07eae8f68b6803ab5d3db6d000016d0dd0ae870075416b95d028b5c03a5aab78a0bed00017aba03800b4bd6f000000
def x18 : List ℕ := [631, 383, 127, 103, 79, 61, 43, 31, 13, 11, 7, 5, 17, 23, 137, 547]
def q18 : List (ℕ × ℕ) := [(631, 512), (383, 256), (127, 64), (103, 64), (61, 32), (43, 32)]
def h18 : ℕ := 0x75f9926c0e99d515af3a0745abce82de00075ad05a3aab5680f6de01d1edbcb4e95f034b5d00f783dbc16af0b405b6816978038016f0aeaba02807741fde0f6da0e01c2da0000e0b3ad340eadadd000b6ba1d5ab56d00006da05755d01c15d0b682d00bce943ba2db40b5d0ae8000000e97bb400b6d5778003a7ab474500f83ebf9d2b87e02ba5740000346e80dbae800e1da3a7405b4eba03a5aa01680b69a5b56f02d5000774b781dd0e95680b4f780015d005a01da15da1d3c0007b5f00ea9e03745b6b740016de0756dae802d159a02b6f801782d757807b42ba1dc1d0007cbcbeda01edab47bc7bc05bc0bd6f02f5b407b682da2de01ea83ba2d5000b4ab56ad05e07bc3de17bdbc00000500005b55de005b6daf6ba070016d1ef37453a5bc1d2f2d5b680005b78001fb741d1d2ba002be006e81d169ef05ebc7ae97ad002ba17bdae80168001eba0b568b5d01d38005ae80b685b41785e02da169d5e01ef7402d05a5a61ed14b40e83abc500bc7c2d2d3d038bc5b40016b16d74005bd5d00e7bce816f02d5eae802f705ee9781de82ba1d5e0f78bc0bc05ae8074aa02de002da16af2be0057c7ebc74ed00f40074bef15d0ea8017de0001d5740b56f0000b7ad740e868005ab5d005a75e7545741aae94000f47b4000bcb6ba001d5740756f00000005b6f6e8e9680000ab476857d40dd16de002baa2d6e801ed5bc1680eaad1b52803abc500eb3403de74056c2d74157de00d05a005eb56aba50142ba5002b740dd056d42f2d5a0ad8b45ac3e036ab4a7405ab6d02d7015d14ed9c2f145a5a0006c742d741cd0ebdbc0007af828ae800a685ae801795f056c76805ae815d0028ae82ba005740d2da700b4e5e1e96d016b8b7ad050e9696f07057400b56853aae801d000745a3a2da05741d1ba0b5d00003601d296f0fc5af8016d0002e85ae85ea02d16f15c57c056c18074756d00bc3a0ee0056c5a16b0f805ac1d06d8aae816d05a5e3ba000ae8ab5d00a5740929b1b74003ba0b56817a8dd16d34000ebf6e801f07c01b2ba1d03ae806c34aed00a683b43d0076e801d2da0b5d00e95f02ba1681d2d3874aa0f414d03a1d51f05a0073b41d2b740050567405a7bc3df4140e97800ee8ae87f78e006ce7cae803baa17d3400f6d574e0a2d0016b85a5ebc140000
def x19 : List ℕ := [6121, 3061, 1951, 1531, 823, 383, 127, 103, 79, 61, 43, 31, 13, 11, 7, 5, 17, 23, 137, 547]
def q19 : List (ℕ × ℕ) := [(6121, 4096), (1951, 1024), (823, 512), (127, 64), (79, 64), (43, 32)]
def h19 : ℕ := 0x6e8b6d015d169d0e96ba000e86dd02de0754b3400aeb601d6c15d52dac05af85ae0001ba1dae8006d8e9d5ae8000b5d000002b75416be19601d55ac56b5c0e9d2ba00014dec05756f00f9d2f03a342ced8016bbe056c3ba00000b54da83aae803a553ab450ea9d2d742d5bc0002f1d2d3ab78000eabe03a0e97d05aa019a002d3a7c074b5d001d0bcf7bdaa5aae815d000702d61eba001d1d15d05aaf816a8740ae9da0005bc1dd50b47474b4002d3a2ba15d574057400a1780b780f79d3a5b5c0178e96ba02da5a05a2f02f2d516a8a0016a8074fdf16f0bca07f6d74000f781403341783d7402de2d7402de16da07eb5ed000bc01d5b68f8016b85a5a001d529d5a28754e95b2ba15d169d2800017bde3e3be0001d57c02c1d0d3a1ba002d74001d3daae0acd007cae85e74dd57400003d7415f01f3ad0b78057405a5b4501782d3a168b5685b42ba02d5a705a75c1d2d2f0003ae5aef81edb40015d16f03ab5d00057542d397ada05a51402d1d41eba0178e85a1d3a2f00754740003aaf6ba003de03a7b687003ae5eae803a3e0db00b5b02b7400ae8bddd5f000e816979794016aaf1785e5ab403a16805ae83d7c0f797ad574017aad003816a80af82f74005a875eba015f16ba03a5e2da38005742ba7401ef2ba000ae85ae8000fab80ae85ef805e2d74070016b9de0e8dd15d70000aebd2e8005b5d3a003468363a7400742ce8741d57c014d0b687e7747b400d8e9d03e742800754745a3e178ee8701d73e0e8ed07cb40168ae95f0bc05051cd03a1ba2bbe5b5c05e01c2d0016d7416ba00b56d0eaf0f787d405745ab6d0168005a3a743af03ba0e80e9d0b4000
def x20 : List ℕ := [127, 103, 79, 61, 43, 31, 13, 11, 7, 5, 17, 23, 137, 547]
def q20 : List (ℕ × ℕ) := [(127, 64), (103, 64), (79, 64), (61, 32), (43, 32)]
def h20 : ℕ := 0xc9b31424674aa1f00f0498c48d543a1b52ab3a60d0ce3ae8068e95d0eaf57680000e94da16f00b6d5b400000d015ba15d77c003434000cb15d25861bbc00db8ef02e80755d17b81d3d7402c4b06bac001c9fada2d56e800742fa2f0eaa9f2d7405f5d38006e8b6f017da03de740aead0003be00b56d15ab74003a15d07455745ab797ad1f1d0000ae805b45e1dd2d2d3ba00016d162da15d16870053c0e874b682da2f3ab78000029a3a7ae8003a7c3a5e74e07aead000fed7400b68168eaba07000b6ba05e756d00b5dc00cb05eb42da0f83a745fc0503a015d00bc7403a5b6805ae8038b42d3a2ba3d753400e755d029a05742be0f81dc7b682d2d50007b56f50068f83ae2ba2f5e7a01d3d17bd00f6a8a02f500bc005f7829eade075743ab5d000af8b79d1a57c000f5d000aebe00a1f38af8501dd5a00ae87416d0b47403bab5f00b5c05a3d282ba0e8b681d402be14f4ae9c15cf80f55540ea80a34bdd7780000001baa2ba732e803b5d0001d0003da65587457c57c00aeabee801d5ef8000cb1474f82be1f0ae8ae85b4ba001d007475dba0b6db4007c515b1f2ba0ee802de2da00e00fed3a017de3e0bcad59800000b5d01d2f0b55d03abc15ba0740b4ee9a074a05a28016b99a017802ba6e803db403b401ba0add052e8374b5ba0001dab5d05abcf95d5b56d00000057c0e96f0bcb568003a5740000f6be00e805bc1b740b6ba74ea9a002da2d5a05aaaa00b45b400b59a0ae83aaa00000159d516d00ef074dd503af5f01f3be2ba0e800002babc00745b4ba005a3a007324805b01b53a745740e9d006c686682d61d3574505b43a73e5b5d000074e9dd7b68016aba0a0074ae815d0abc000acb456e802d1d38e56c1f0e8bd6d16800ebc0ecb6f03a01d074b7b83a7401ed740005ae80b785b4716d3a00000e9d0f6d0514000
def x21 : List ℕ := [2503, 1531, 383, 313, 157, 103, 79, 61, 43, 31, 13, 11, 7, 5, 17, 23, 137, 547]
def q21 : List (ℕ × ℕ) := [(2503, 2048), (1531, 1024), (103, 64), (61, 32), (43, 32)]
def h21 : ℕ := 0x495920ad86d68019a15960e8168e86e87ae803ef6f005a077c56e95d000dd2d7c0005b5d0eadbc2f003dae178bc00ae9d0e8eaba000ed74005b41ef03da17800747ad805ef69a0007c7cbd7968ae94003a5ebcb40140000b783743af5d52e80002baa6d002f755d005f78b55d028075b42d5574005b40a0b5d074b6de280b6f0e15d2f05e0b4bce816ba0b6d015d05e05bc1ed7402f05ebc2d05756d003a000003af806f80eadbeba0b78000002bbc50ae9782f0016a82de0a696b80003624a2d5d000bce8ba01696dac0be805e28343ab782d7401ed3d74016a8000e98ed0b5b81da2d743a00a5d001ac3add001b7405bce816aba71d6a9c3a7c1d5e07542df68143f6814070edd01f3a3aa00eaf17815401ea8a05633415d0eaba0f68ae83e5a001f0b2ba0bcf780f5d5015d01ed74015d0a00074ae8e8afba74005a001edae81d003e71eda6803d7403a00015d7403ae805757816b74017d56b45a05ab68e2d740dd00bef01df5d000bd6f3da074028bc5b40a00056580ae805a754ae8ae85b45003d2f3a07c74ae803a2d74aee0b400e9d2d1d500f43a7c2805b6ad02db6f0002ba147000eba03aae800edd00f96f00f5d0bc7ae8000f6ba1d5e03a00dd0365e7405ab474500cd15d00e9d385ae80064c63ab682968b40e83a50000
def x22 : List ℕ := [487, 313, 157, 103, 79, 61, 43, 31, 13, 11, 7, 5, 17, 23, 137, 547]
def q22 : List (ℕ × ℕ) := [(487, 256), (313, 256), (103, 64), (43, 32)]
def h22 : ℕ := 0x4910c6340599934143a15590b3159b2281d03a5741d5ae8747cacb43aaae87c00ae856e85742da1c05747474a681d5a296db4000000001d52c599340024b16b20036cb03a756ba0000d365a3d5e740064b43a742de2ba02d2ba0f47b455003742ba17a8b415d0b40036c903a6d6800e8e9d3aae802b7415d0ead3400ae83341681ba0bc1f000036c5a5e7416f0ae82ba2d7505742baaf80000acae837405e756d00f8e96805e3a50f9451edb401d16da2ff6a8178e85e0b4550016d0003457433417803a5e5bc1d00bc16d7c02f005741d0eaba0af87de80ef8b69a015d3b7800005741d5bdd0ee8ae85ae800b78ea80001d3a05ab47aa2d16ba000756de00fed02ba0074af801d2f01d2dae800b6ba001dd2d5bc7f40000015d3b61ba0b56b8bcea800f96d74000006cd0746825817406c746815d0dba00b5c50e81d51f2b6a0ae801aae800b597ad00b78000065e8652c61d06cc65583a15d0e9ba0eaf0007b6def8707000a1d2b3ac3a01abdd535d0000396f816ba16a82ba001ba75ef003ad740a2d5001d59b1a86e806f801ba15ba1f1e0ba57c00dd2ba03dae816d000000f6b75d0000add001d16296ae8ae8754006582ba178b5d001f1d000002c34aead668df0000159a0fa9740ebe0ae9ce8000db34029b5d005add01d2f5b7b800bc74b6a8002be0036e815d0bd5d0b5f1f2d3ef4002dee000bc74756d74b5d016ad3a03e7a1d000005742f5e0bdd1d2dbc0000b7857006682dae800e9415f07c000dd16ba1f0001ba74ba000f9c694003a5341cd9a0000d3401d3414d16974029e615d147de8bc17bd7403ab4516ba0b416bb803e1d5ae8ea80029a18eaa8d0001a3778057c00196a6806e8bc695f00adba0003ad056e800
def x23 : List ℕ := [313, 157, 103, 79, 61, 43, 31, 13, 11, 7, 5, 17, 23, 137, 547]
def q23 : List (ℕ × ℕ) := [(313, 256), (103, 64), (61, 32), (43, 32)]
def h23 : ℕ := 0xd89112208680492c003aa5d1eba1d76f800001616e805848d7076c5aae87403a3a740dd016742ba03a7e1dd0edd01b6000343743aaf8015d179ba0001d5a57401edb402da5d003a5d006e9ed74002de0003ba0b7f75f00032e814ba076ba00eafae803f000dd3a756ba0005b69a03ab6ba1403f007b6d74280a3db795d0038a00e801d37805b6d03a5a00a696d70005bce8b4000d0b7402b615d756dae803a0005006e86e9ed5003af6de38b5d05e5500f5df1542de6e80017d00b6ba05a0740000dd5ae801ba06587c0b2f15f2da7c2d7ae803e7edd1685505a000014d0a5d03f5d5768a000ea805a01d1a1e01a2b741fbc00acd16de002d3a5a747400b5d3e0001ba2f74681795696800574680bd785ae83a74005740b7be001d0eb8b68745005a5bc0e9c3f0af815d05a5a75d001742de000000dd15d574a005742d574a074f87abc76a800ae8000003474e9a017ba03a742ba1d3a3ae80b6d07d6ba00a00076e8d8e8696f000005b400037419a0f9683f6d74003d000ba15d0bcdd14ba0fba00000eab7402bb40e97407bd4015d15de0eb634074e8ae8574f5d02da15da03b450000169c003bf6bd740016fee9401d7a16979c574ef94071d0b68505f681f1d0a000f6ad2de16d0005b4002db7816ba07b780b6d7400b5d000a0501e2ba3ba740e9d17aba000387f6aade1ba002d3a2ba15d3de0007474179f17ad700e3ba5bc005aa5ae805000ef0755f000003a3a7c058cba00cd07c1f1aa000036d4ae8af800a6800
def x24 : List ℕ := [103, 79, 61, 43, 31, 13, 11, 7, 5, 17, 23, 137, 547]
def q24 : List (ℕ × ℕ) := [(103, 64), (79, 64), (61, 32), (43, 32)]
def h24 : ℕ := 0x32c160cd00b089361834b5d32e8056e8af8bceb0ee940191b1b2f806f806df005b450b743075ba00326c7543a036376dd00e85b6df5d00005b6de0051782f574002d3415f05eae801d15d2d05b40001d2dae8334016ba05b68000036da016db68169f002d74000000fbe05a347c00aeaba5b5d052b740ead3a500e803a00179d0eba60a58c3ea3ab5d01c3a5ae80accb0680e8e85e014d0d92c00b0b3668029a0002f75aae816fbc29a0ae87543aa01ed074000e85a3e5e1780006dd05741f2ade000e0374caf8a05016b74000000f0920ae81a002cd9a00cb0741d3741ba16dab416f1680016bb4002d3741a0e8df15d0bd5ba02a80005ae81f00e69d3aa5d000a5ba02deeeabb4500f79d05a7003af80b5d2d016dbc5e5aa05aa0000ef01ba3a57c05340574774f7801ca2d75abc3b405abc55002ba3bb42d05f403b42f2da16800bdba1416d16d0b4e8003da74169c002bb5d0057450e000b15d03b42d1cd0005947474e9b2da2805340003a73743674681d55bc5add1d574001d0cd07b402ba57402da00e8e8000029a1d50b6bbc01ba29b42da005b78bdebe02f2da28a0179457c001d1b2d01d57780374b7801f3bc017ba6f801a6e800003674e815d14db68005aaeda00a5d03b43af87003bc2da743d5b417802da741d2bde0702d3a16db402f0000a59a00ffae803ba55005d06e940dd28740e0f95d500003f1b340668f6ba00069f03743ae1ba0e80074e8b4d029a140ae86b606f9780374b40017801b3266c3a675403ad6805673aebc3ae2d7c0f8b5d02800d94d016d26802ba1ba2dae9f00bc74e800169d0a005742f3a681b3a34dd00016d0dada2f742db680000b6b7401d2dae8074b55d05742da1d0028002ba0e94b03e740e9c5f5d380b5d00b6d02ba016f003d5037400006e8b5d007d40dd1eba2df6be1f5a00500006e836e873aef8000746cd852b5a1d0ed9a014dba00159a2dae800281ba2baa0056c2be05e15b2d505aa2d03652b32b52a853740057000
def x25 : List ℕ := [15607, 8191, 1951, 313, 191, 157, 127, 79, 61, 43, 31, 13, 11, 7, 5, 17, 23, 137, 547]
def q25 : List (ℕ × ℕ) := [(15607, 8192), (8191, 4096), (313, 256), (191, 128), (127, 64), (43, 32), (13, 8)]
def h25 : ℕ := 0x524355ea6e865d005ec9a002d01d616d303ee806dab03a668ab5d0700e99a3db6de000ad9a01d56e82d3a3e1d00000744961b740069d57456f80b5d03aaea8002ba0dd034740add00000aeb03b5d000aea856b5dc15ad770eaad2d7415d1f0075e707b6ba0179694d95474b6801ea9d50ae94000dd00007ae8af80e68b6d0574b7803d74774f682ba1400d960002ba000dd57c03a6eba00efa03a5b41ef1ef0ae83e57c002d5ae8143aa000e8b5eb7401ba14d000eb96d5eb68000b4e7681d1d0000e9b65805ae80e8e8b683e5e5bcb54003a003a1d0dd0e96d074f814d05e15d0f85b41680005af80f6de0005aae818f8755d01a6e815d0f6f0774000eae8756daa000b55d05743aae8bdc0055747b6800b474ae805a2ba05e3b80755d00696d07ae805ae80eada02d7b40b56ad028b5ed0280747c005b415d0bc0e8e95d0074bc00bc7ae815d0b68b4002ba1ed16941ed169403a017db45a0074ae80fbfbc0017be03e7b680f6d00003db68015d03b801b340f59a02f01dd0ee87ae9aba00bd7bdaea871780001f574d6d003be2f503d2baa1eaaaba0e85050003eacd1d002d755f002db40ae85fdd3e0000e96ba07b4dbe016f016da000ae9c03a03a59f00f6ad65ae8002ba701c029ae803ae816d1b63d74016de0001d56f8074ae8143a052e80a2b7c0acd0003bb6d17800fd742f01c7b5ba2d0d0015b0eb9dd5b402d00a0b6d574014000f84d032d581d33475b781d0032c32680d36582d74075401ed7c03743ae000a6f03ae82da5a2be0d0001fb68075c15f5bc03a6e874ae82db40003a74ae85ae8001a3ab6f0003b5d00eea016ba1f051d1f0756d0074f4c57402b53a0dce2d05a3a63a7450ae8056741ad3ade2d0717f028b40e80e8f83a515f56e800756baa016d50381c2ba03ab5d016d169f283d00077ed016af3742f028be8a05b5c3a0b5540
def x26 : List ℕ := [262111, 131071, 8191, 5503, 2503, 313, 191, 157, 127, 79, 61, 43, 31, 13, 11, 7, 5, 17, 23, 137, 547]
def q26 : List (ℕ × ℕ) := [(262111, 131072), (131071, 65536), (5503, 4096), (2503, 2048), (191, 128), (127, 64), (61, 32), (13, 8)]
def h26 : ℕ := 0x2d20ce8dd00b6ba0aeabef8000a74a682f3de0e9d0e1d3da1dd0e9540f968001f1eda0500cd002ba2d5b5f00074ae857400d9caeabe003aae80743745a68500b78bde80386cb5d05bc00f85ab6f001695d02d28b405acd029e0f9e801eaba1f00ae85bc0b681405af42b32f57401b5a0b7875816aba70702f016abe1f055b5d00340b6ba002d768056e8016b03ab5d057402ba7038b56be00003ab75d0016de73a75d000a00e95d0000b6d74000e86c74e802d0b683ab68000b6dbd405668074003a77c3aae801d774e805ae82ba2da574282803aeeabb780003a2f5add00b6f016ba02df6b80b6d1c0e2f000778574a003a1d7ae83a5bc000e3800adf0ebe00a747c3a3a3a70740f5ba000e80abdd03a5ae803aaeabb5d00001d0eaba15d07400b406e80016b330e8a564a62da01d5740ead00e9f056f5c2d2aba16d15ba005a74eaf002da1df2f28002d3405a1b2d1ed05aae8745ee0b540ea801ebab6d74000aeb7400ae97af2f5002d2f502805b682f3a00bf800d8aab74052ba0b5d016ad14e9d3e015f0eaba03a3ba2ba1e81eda0b457cb4005e5a2803fb405742de0e801d5f6f0015d2ba0007b47f68056ca16d3f5b4001d5b5405a5ae2d3a505a0ead0ab4f79d1d05f78000b407e768551c1d5a968f43802f3740f7be00ac7474516d16d072d72d5516a8a05e5aa282da2805e5a1d3a1d05ae83b8b43ba1554057407aaca651eda5742bbc0000b55cd147ae801d73a741cb6870f5dd1682d5a6ca017968b55c2d702f516aaba15d7407ae8b5680f68fd40002d2f15d0700eaba05747b7801d57ca5b400b6f7a00168b5d05e5745a016a9780e3e5e5a074000af463a741f3a0b687c2da281d3a05b42d05b45168f40e96da002db40b681d3a743af78007b6f000ead3e5ee00b5d01d2d000778bc2d05a5b43daa00e8e8e85a00e943a01fada0005edba00a367b6ba005b6f0002b2d516da016f5ae82d5743aae80002bbc000d955b7c0003341d3743af6ba0000756ba0ae8774005a7401b557c15d179d70005745ef68f785a7c0003a38b6d505ae8001d075ed00ebba03aaa2d503a3a701e9eb16d00eb9b2d1c0ed5d95680e8b47b45a74f806e815d3b740574000f68b4eaba005bd5d00168740756d5a01c01795ed1682f7000
def x27 : List ℕ := [524287, 388111, 131071, 8191, 5503, 2503, 313, 191, 157, 127, 79, 61, 43, 31, 13, 11, 7, 5, 17, 23, 137, 547]
def q27 : List (ℕ × ℕ) := [(524287, 262144), (388111, 262144), (131071, 65536), (8191, 4096), (5503, 4096), (2503, 2048), (61, 32), (13, 8)]
def h27 : ℕ := 0x3a5b5d5740015bae802f746aba001d740e9ba05743742de02d74074e28006e8755d169f2d7c00016d5a6dc02d5b5b2e8005bc001edb5d1d7b6800000e83aae800075eba0ae87b43a002d3a05741d2bb400007c6e83e169d000b69a02fadd001d2db40015d5a696f00029670a696f002d7405bc2f3e3aaeaf00005b6d0002ba0e978e9402d7b540015d06e85b416b740000b555f057c3ab783de17ad00003aa75456d80f8566c30eaba02da2d5a5af80ae8005aaeaba002fae80003a5a03da0ae8756d01eba0574005b4001d14d029a07742d3aa14567542bf001f0a4ce8747433a2f57400ae8af83a7003aa6815df05343ab6801d5f4057541d501ba0f545eab401f7fc1f9c2d0ed15475b401d281d3a0e9d3ba017af001ef0f6f02ba16d0005eb5ed00ebba0b4acaac158ea8754b5c005745eb4f402f567a07a742d551795400b4eada00b78eed03f68282bb40eda0a2de2a80b4ac6ac158ea8754b5c05b473a2f70b56ad015d02ad07f42d5aa51d0b68a03af1696aa8bef0281ba074002d629d16b85ab5680ae815682da169d528e85a03ada5e281d280b579d03ad52d57c0a7a38f785a0b471c0b4e85aaa1f2a8b782da03d516d1540f54a01d2ba0574a1d282ba0b6805e74acd000b6816d00ea7c2f75e05b6de00bc0be8b556bbaae801d68f9c002da2b53a73a3a5000003f5ee8b55d05a00074ae82de2db7801d29a05b43a28b40074ae80eaba2da15d0b5400f87d7ba01eba0ae8b5c00f78ae8756805aaa000052d5d16f074dd03d50003aaeba03be7b5d0005e5b42f02d002b747b68000ebd74b6d000bc74bc1d2be002db780f8ead0756d01d3bc0053416d00fdd403743babc00000dba075d01ba0ead7c016ba07b6f00005e74eaf00747c2bab5f05742ba0002d74005ae8e8fdf01a57400705b780006683a75b6e80005af81ebabceaba000005e74b5dd3a003ba740b5d05be803ab42b82f2f516d05aa003dbc0e8e8500056c66805bc5745e774b5d00b5f00005ad8adf0007b7de0ae8700b682ba1415d1ebe574b5d02d0005ae9ed05002d7c1d16f0f6d000707b6d007c000
def x28 : List ℕ := [2503, 313, 191, 157, 127, 79, 61, 43, 31, 13, 11, 7, 5, 17, 23, 137, 547]
def q28 : List (ℕ × ℕ) := [(2503, 2048), (191, 128), (127, 64), (61, 32), (43, 32), (13, 8)]
def h28 : ℕ := 0x3a656c1b5a0a680ace9b01d72d3e3e05a680755d03801da2d1d5f6d3aae800016ba0e695d00001d50d0d9340125ae81d3aae8005743a742da2dae80056e80ab5da0001ae53428f4007474e9f3e02ba1d3740695d05741f1d00003a737401596057c15f02d3e5e756d002d3ae70e0169796b82f00e9d5f15f02d0b6daae8005ab5d0002be1d0b5400dd0bc5740755d074e9400d95d0002be17800add0acd15ba02dbc0074ab5b003740007ad8a7a364143e1d382b74000e05e0e96aba01fb659a00d740000add2b6e8000534b03ae802bb416de02f755d003345743aaf82ba1d70015d3eae801ba1d5e297407781c000e5d6d1691dab740c05e2bde1d57415d179d1f0000566682f62db41579dd740575781d5ae8ae943a500003a02bae802d5ae805342bab7800e9edb68016d746cb400000032c32b741432c524b00dba075ba00cd03ab78000edd02f33417963e000b6ba0074dad03a574074af816805e0003adba005575d01d2d0145bedf5d01d00e8003d2c1d77b57b80006c0adba7402d5aae81f5a00f95d05741d2d5a00ae85a0003baae875ef1fdf5d002de00f40002d1d2d5e3de074ead740071696f0ee805eff80b54716d0015b05bc3b4d0015d53402ba16d5ae15d2801d7754005742da75c29a003aaea802d7380e805bc5745aa68000ae8ae81d5b40eaba005aae805abd682f5a2da5b4003aaa2f2d16f3ad015f3ad014287474000b69a000bc74dba00b7a8bed74005b7802f5bc2ba1697ad00074f780f8005b4d00b5d003bc0f785743aae9eda0000b6a8ac743ada0a0ac74397b8acd83a5a00000b59a00b5d02de2f3a00eafa02d6001ede03741f16f03abd6800756d01ef0ee85eb55d0002d1ef05eb41795405e03d7cb6aba00057cae8b5401696debc05015d05741d5b40ae8b5c005af6a83daa2d00f807bc75b6ba0007a575ed70016da00ef0b56805eb781fd0bc3e070015d0ae85e7bc00ae85a68073ab680574282ba1fd1f81f71fb805eb5c5aeb400016d740afdbc0032ccd0057416f15d0ea81dd0b54505742d5b405bc2d5b4505aab7ba755d0000001f3ab6803da0b5ba016f02ba016ba05a039da2daa016aa80006dd02dab56d05742de0000000edb5da000add05aa056e8e7406d8e3a1963740d00cd000016f500
def x29 : List ℕ := [8191, 6121, 3061, 1531, 487, 383, 313, 157, 127, 79, 61, 43, 31, 13, 11, 7, 5, 17, 23, 137, 547]
def q29 : List (ℕ × ℕ) := [(8191, 4096), (6121, 4096), (487, 256), (313, 256), (127, 64), (43, 32), (13, 8)]
def h29 : ℕ := 0x14a9b6215b53032580aef000b61d5d70ace9d15d003ae82de001b5337453a6d5d0037453a756b7400056add00dd14e9f3ab5d7b6f0000000acd000b1d16ae8074ebd7400056c5d00af853eacd02be15d5b5f7be8b4bd4005ec5a5ea0000001d5af4f5d01403e1d5b5d05a00fed05ebc000036c37415ba03ad3bae802b2c74037456c56e81ba1d00756ba0000ae96f005b5d005b42d1680ee8f80e8007685a3a5e2be1c072c5745eb5402f5ab400755d015d0f9695d07b4001d3a80ae85740b4af82d2d1680b456abd56817a9d0b5de87a005a550005bc1d1d2be0af8af85bc005a5742d740f6d00e940003a6e8005ae80eaf000e95d3403745a69ba00e8003742db680f80f86e81d3800bdd5ae802ba3a0ed00057402babc02d1d1d0dd0beda0005ae5a2d7416d0b683a1d2d0001edbc0a28b6f05ae80015955d14ae802ba16d745a1df05ac56f78a03ab6ad003fb41ed1c03a7780b68b417978e8e803a5a005742f001c0b4aca3a5169b50745aa1dd07416de0b78f5fbde000f540563a0b6d0576806e8b6b81ba282ba1a0500fcaf874f803ab681d5029a0074f8bdc3e2adaa2d50e800e986e80eaba01d55001d2d5a05a5eb6800b5783a7c3a7c03abc5aa016da2d7c0b6f0001d5af800e746e800742d5740bddd00b41da8e9f0ab43a15d00ee8742d15d1fba007a3ae0e5a0575c00565ac7405757b82da0016bab5f00001d52e805a001ba1d3aae800b56ada655e3a0003e5a0eada055743ab40b5d45ebcb4b5c5005aa0b55d03be00ae85700bd683ae9db2ba0e000e94005a5745e0a7fc705a6d4cca2db402f2af0d9c7740e85aa3b5a39fd0e9c178e80b568a5a2afaa17d05b545e03a2da28bc16fb42ba1d0005fc5b5416d143a0e9554516bad71685aa2d3d5abc00e038b4b45bc3b416bd740ea81d005740f9c5a51c076ce8a5a001d2adae80a1d56d6857400178f97a81d0b55d0ed0028a0036e1d2f1d1d00aebf001d2ba077469c3e7680005b5d5eadd05b5400003d0ae81d2fbc00b6da280f45e755d2f2da02d003a57c75680000eae801ed16d743e3a3e5a0001c037c1d6e802bfc056e817ba0bc14d0346e815d03afc3f07f45ae870016ba3a00a6805eebdae80003d352d285a55b405a002b741e83d7c02ba15f0b5d0f8001ef1d52ba0d8ae82d7001df2f1400ae815d3af6f00000
def x30 : List ℕ := [313, 157, 127, 79, 61, 43, 31, 13, 11, 7, 5, 17, 23, 137, 547]
def q30 : List (ℕ × ℕ) := [(313, 256), (127, 64), (61, 32), (43, 32), (13, 8)]
def h30 : ℕ := 0x90898e99b1434a0b42d5b2c00eabeeba756ba000000adabacd1ef0cd1eba5add00003a2c575f015d565801ba0b374574002cead01d5a77c0dd03a005aa683a6e805741f00b4ae816ba029a5ae8002d74000000bfbab40e9d2d755d02f3af6d5ae80bcbd782f770002d7b6af2f5f680000e95d5b6805b4015d0bd450000162c2d34034e83a5aee80bd68e9f0005742ba2d3a57c3a3a5a0000b5d05ebeda01d1f0016f0e8000002f3a742ba3d05742b740e2d1d57405a5b4380036742ba14d0d5e001696de14179eba03aff80001d2f0743a3a3829600000000e8684b06dd0eabb7800007cfede02baae802ba002ba0b40057780b09616d5e03d341a7403a742f15d0e9dae8000756d6580eabe5742f574e8500017b65800000eabe003ab5d1f1a6f800f9d19a1df002d740b5d005e5aa005e7bcbcead743aa0001f83be1ed74000000016de0ae856e81edbc2da14016bae80000e96d76d00016de0005ae83a5af78003963a00b3a1d0b42581259a0001a345edd00a694003ab680f8aeafaeb940000f0d8b2d0dd057c0036e806c2deae801d5740eadbc005756de00b68a0002da0e9d507741d2d01681d5755f00002b1d16d30a76b34001db61fbab40be802ba57c00064800737401d00d8dd14e9961f57c0037453a6e87ce8e80001be1d34015d0574286e82ba00e940db03a37401d280ad9ba02ba03a3a006e876816ad16800ef805741d1d60f8f5d00b32cb6002badd00774d03bab4d00036add03745af8005745743ab6f002d5bdd001ba000ae874e816d756f0007ae802d75a1ba0e969780b6d05a05b42ba815d000000756d01d2d76857c3a00016b7c2baae8001ba0b5f01d774e80f8574140056e81d5342da742d000ae83e15d2da00b68b55d5740f9d56e800002d5ae8ae85bc05e7474eb785a0000beba17801be000e807ae816d7402db42f00000e95b7403741a74697be00001d3e05bc2f1d3adb5f2d001e80e03a02ba3a70281d3740000fcf8e9baa0ae8745eb5d29a7680000d900e80007caed006ea800b5857416b1b616d3057e80052e837474003740e97da3e5e00bd4d1d0e9baa0140000015d3d6ebdf6ad740ae875742d3405aa00000003a5b787a7aef40a00057c56d9600076875b0004982cd80645983e1b52d37c03e1d280747405ae81c000e9a000
def x31 : List ℕ := [43, 31, 13, 11, 7, 5, 17, 23, 137, 547]
def q31 : List (ℕ × ℕ) := [(43, 32), (31, 16), (13, 8), (5, 4)]
def h31 : ℕ := 0xc92012412244c0c93048c48d8a74001224220484488d40488c90cc680b333891910f82d74b5f14d0702f7000e9d76492a680003ae5ba01a5740696ba016b7402ba17d1d5a0ed015d0ae8754007a574000ad9a19560d555743a000595b0755d00ebba003aae815f0faf015f0eb816af3a0ae83a2da01df0e87715d03a14b15ba03ae8077c5bc5e000b5d2da05e3aa2d5000ae94d0b68e000a1b52bbe2db40074dd02dbc03a5a00fada0b42ba070e8e8ae85a01d2db4016b74016d743db41400ae8e95d0000fdd2fe007f4168b6d7c00ae8015d000ed857c3abc0755d00e9dba002bae1d39d017b9d7de002de02daa3d5f4505ab6b8283aa5bc0e7477c2f5a07015415d0ead03d7407ae805b45aa0ea9cdd2ba340005015b15d0f87c3a3ab41e803a5a2ba0af80ea9df1c16d00b55d0b578ae857c0b4e8000b5ba2de0074a680053a74381d53a3a3a5756d0001d3e2d7c0b40b403d34f80bc02ba03e57400e9c00f978ae81dba01e8e85517a8bd400001b740bc57470a01b17b8124818eba74050593d02deb4d02ba16d77800007c742f75f2dae800000001d6169a01d0c960db3a0000363a1b1d0178da99f9b6680282be0db6074d9d574015d0ead343803aad980ad9c1d375407403ba52d03a5778074b4057c038aea875bc1d0000cd07a5b42d2ba0e9dd3803a3a5768005a5bc1e800b6ba00179eba3a005b5db4000fc003240d0ae8b578168e9f0dd0b5d0003de2da05b451dd2d001dd2de007a5b4516a8e01d55aa1dd3a05a2da00005a361d51d0e9f0743ab4d0eb80007546c3340bce85745e755d000574a0f6f02f03a5742f002da0f5d0005b5d00b68f6a807380052e82aba6e803e03805adbe0a005743a178000074695d1be3415f1d0ba1d7c3dbc5eae8a00003a32cc5755f000f6ba0629a1da16969d0001741da207474e80e9d0b4002dee0b44eabd14169d0ae8b5d74001796daa0f54ee8b43e0b78b5ed00ea8bd6b8179d52deb400b4ebca0e74a0000f817abaa07abc07a03da0acb54555e1d514b4e855a29d02d3b96d000e96f05b45eb68a02da05743aa16ade0ae805aaa2d5503a75bdd00550e95403a7436c01d1a02f553a55a0003b6ba007aea83a51c3b43d015d57401d5000000
def x32 : List ℕ := [31, 13, 11, 7, 5, 17, 23, 137, 547]
def q32 : List (ℕ × ℕ) := [(31, 16), (13, 8), (11, 8), (5, 4)]
def h32 : ℕ := 0x248245900242248609124410490448b1504f00012c0e8dd0362c682b742466c680024b02c58334334001b52c0b4e9d0024a6dc0ed0ea8d50c9b0583a33aa1d574016b3400ef83ab6b74001cdd05741ba0ae2ba0f8b5d01dd0f6ad05ab4b69c002d5003e574140e8e8f8001c0e801f969d1a5a69f5742f00000e83742f74e80016d3400e8dd01f02af7ed02fa5740016aba16f7c000e80001b32ab01a331b6032b40d02587b4ba0019740eeba01fae8074e96d03e000dd3aae802b740b68abc01d1d0a000599ad5705add002b742baae8005a68ae8bd68016d00eadad805ae050df16f3a3a5b43a574a01f00015d05f43daf874e8e800015d3a01d0e87ae80a2d5b450ab585b416d073e2b53a550bce8179d02a85a7005bc382d73d5b5d016d00a00032c1619741ed7c01ebaa5d000050e9920b419a2ada287d4e9fb03a01b61b2d05745ef6b6e0db8000058d86d681d37403a5b40e8ad85a7a74015d003a7ae805e2d5b680036c2d2b15d1ea83400aa01d3e0e8e969780b6d074a02b7400034e8162b61ceba00b6fa00e80b4ccaf8af82a8375477540acb5f380f6f2802b2f1780b7d05505a6cd47c0052cb30574e9ba00029650b47c0056c29d145aaa7b4c74ae80a680741686943a093000b60da9a03a001a16ab487403746807c74e8ae850575c0149559ad02d551d52a8b55c0d95d4b54f45a2d03a728ae85b400e8e8e805743f0015f2ba74f6ba00000563205832c29ba00e8dad2e80016b07c2b56dd006e8007cb5d036abcebae80b5f05f5d000000016ba05a68032c3aa780037c2aa806954d01b3a2e80dd0d3e03f3a5ae816d2da2de002d19a01d1d1e82da0005b6ba5e70000003a5ec567458016adb5d000e80e94e869f02d000eba005340ba0ede0e9ba000a6800df1b2800d94ea94ba014ba03a00e9601d2f001d628eb7c005ba01a5016e815b14d000cb8cd99d015b2e8001d5b4e83e00068e800000
def x33 : List ℕ := [13, 11, 7, 5, 17, 23, 137, 547]
def q33 : List (ℕ × ℕ) := [(13, 8), (11, 8), (5, 4)]
def h33 : ℕ := 0x9122580162c2c26af000d0b1d8ba096005f0cb534001fc2ba343a6e8003a5743a1d70566e81edadba000576bb40004d0f5be0668aef0005347ae81d3e1d1d3aae800b7800e96d03ba0d0ebda015f00015d3a03474dd0a016de01d28ac5ee80e803a35b6ba005074a2ba00003a5374005aeaa8074ca6e87b5d05af800b4e8cd0eab34000d2be2dae803a3ab6805a00075c74eaba340016beb5d0002d742ba003e2f3af1d5b78e071dff1780001f36c178e956ad1d02d396b83a00002ba16b6c0002b745ae8a075d03a0002db5f00eadae80ae85e3e51c003e3ab78380b5d1f2807b40e0f14f800074f9f0cb06996cd003af85741d2da1400ae87742daf801ba00bce00002be1f374add000004b074add015d0dd0e9d2ba0015d16ad7afbda0000e016d0a00b4cf0d1d741d5000ae807c74d340b5f074ae85b45f4000019253e5000000b3ac034000490459040b3340090904844c9818908930488d44894a3400d01960eb1cb381f069974009a0eb740ae99a0169632d7400002d76ba001d340ae800dd0a5d0000e8ea97402d7680a6da056e8574074ef8740074e000a6daa02b7541e9782fa07400b7dae9d0a0074b6f016d500006ce95d06c7683a001a02d2d536e800c9d0a00003acba0052e80d3416f3a00074e8d859686caaeaf01ba074ae857400003a56686e803a3aa5a07540740075b16ad57568000000484488cc1213326655740012132ab1d14eacb6d15d17a81b60658374cb0eadaf80001f1d1d0b2db68001ed74005ae80ed74000160375c56c7a36e82d742f3a001699a15d074b400dd0005a28000567803ae0d1b3e7402ba1d6c6805aed1402dd02ba3e1d7a1edae81dd002803a1e0000076486160e8364599d001d16e8032cd1740b40032580b5d0002bac501da0012312c30373a3e0b2ccbe0006cd03e3e140192c1d1b1d0365a1f5e05e00dd00000
def x34 : List ℕ := [61, 47, 43, 37, 31, 19, 11, 7, 5, 17, 23, 137, 547]
def q34 : List (ℕ × ℕ) := [(61, 32), (47, 32), (43, 32), (37, 32), (7, 4)]
def h34 : ℕ := 0x1633405a556c1a0cd0ec9e00b4cbe0f6ba1d5bc00003a160d52e801741d3a7c5746e8703a52e80ba280ed7c01d6f5a1781d00002d75d0076df4ba0000f803ae000d9740197415d5ae8074001b7415d5747d5daf807ee9c5e0f780002de002baadba0b68b5d159605ab5f5b400002daeada00000575d00015d0345ee8e15d3743a755d7400016bb6b80b5eba1ed34001c5a00b6a9a15d0002ba0e8e83aaf816ab8adad000b4eaba003a2ba00159a2dae8001d3e0a0002e86e9697401d76d002baaea801ba0ee95d0342d00032586680163a3a1d74e850057c00594d0009a0f85a006c74e87568050075458746cb0002daed605168074aea80746e95b6301c00003a3245814b475ed6f8aebbe5000015d005b4b5d0b4d0140ab4f00b699a01be2d7400ea83ba14140077581595b660743a02c9855f542b33a743a2f01df0006c2683ae80a6806d9a016d140add1d1d003db45af87ded028005ae816dbfab85001d1ba002d380d0002b243ae8075dd1f192c0ee9d5aed7400bc69c0002ba6dd000ebbab6fb680000680ed00740003aeb6d800015f03d658052c74e8029340b5d033c29b40f9c001d0b340dd3a74b5d07bf9d7c0a02ba774000000a6fa006ba03fd5d05743aa05743aa051400e92bbc0c0ae980e80091d5ec0ae81dabbc0c5a58f69a296f00002abe70ed601d35ee82816d0076d000b5ba00e9cb5db6be15d0a0e0014001d2ab2d15d1c03a74dd0bce96af07002d742d7c15f0bd6d000cd2d3a0000ae8341a2ba1d705bc2d2b056f80168b45754b5c00b6874e87541d0016dbed01c516ab8e01961d66800db6c0002d5ac3b2b70e9d0ae3468f41f5fc03a7405343aa05ab4e8168b41eaba1d02d0016d140bc3a342ad0003a56dd003e1741d77c5745ae00015d7c00b1ba16bb4301c32c75168eaf700000
def x35 : List ℕ := [991, 223, 127, 73, 47, 43, 37, 31, 19, 11, 7, 5, 17, 23, 137, 547]
def q35 : List (ℕ × ℕ) := [(991, 512), (223, 128), (127, 64), (73, 64), (47, 32), (43, 32)]
def h35 : ℕ := 0x1b2ab3d0e8bc0d95558fdd6e801d5bc57c3da1ed7401ba16d362f0005b5d7805eae85aa003a7c5e756f01ed2db68005a5b780015d05aa280eadb4000016ba03a53407474bef001ed07dd3a000bcbce85e0000012c1d2b740df15d774ae850000074ada9d05b6874a002d71ab2b515d0566d415d0ebdbce9ba00001f056b42de28eafbc00b685acb402d5b680074b682da00aea800ed88aa3a16ad37403a1ed015d15d4f7817d0a03265a6a19a2d5e73de1d3800b68a685b470159a00b6d016da007c6ce87a02b353aa2d53a00d1d0ae805a57a3a2d01d28e0bc7cb780016ba1d2f000e9d0a0b6d1c1f6cb0b40052c0ab5d0000eba87aeb4ba615d5b5807400174c0df56d80e0e9ab21e9d3057545eaf6d74016ba000f5ba0001b641dd35743a006e816b0ad7b82de2af7bed74000f5d5b6ba3a574000000b68b4e96f5e2d2d1d5b40140002f16ba074e2f70bce9d1ba00000ea96d7405af801d3de0ef7af2d53807416be0007474ae803a5ae805e5b42d5e1696f1cffbd01780774a3d003da5001edaf8e003a5b696f0ae9780743db6814002f3d00b78074ae8bd6d738002d74007f7da3ab68075785a01c00179d1d2dfc001d1d2b743abcf9680003e19740b7803a7b782de3f005bc2d2f000e95d16d0b5d2bab68015d5740002b3a16b0d9d502f0eabdb450ea82baa1d516f1d69ed05a0bc74a2d002db40f7b803db5416d517abd740f782d001f5bce8017a9d3da0740ae85eb4168e2ba17ad05a38b4e80000002da2ad7416b85ee68cd00007f6d745a0a0074ae8b685b40d9d0b5855aabd78bc05b403a757816d07b68178e0000006996daa0b58ae8aae8b4e80e802dae8007ae8a1d7aba740e28b568a007c75b16d007bc1eba1ef6680002d168ae86f82d740e05b6807ca0005ee00
def x36 : List ℕ := [191, 127, 73, 61, 43, 37, 31, 19, 11, 7, 5, 17, 23, 137, 547]
def q36 : List (ℕ × ℕ) := [(191, 128), (127, 64), (73, 64), (61, 32), (43, 32), (7, 4)]
def h36 : ℕ := 0x3d7406d45aad86cea81d5ad8002ba2f1a0b4f6ba02ba6ba000005742ba0296ae802b51d3a0b68743e2d2db6805bd7d740000ed1b740ef7c0006e94d0e8b00168001f7bc0755d0aeadae8002f50074b5b74056e82ba16aaba00000065a8a374168eab7c03aeeba000a5ba005d0768dda07400ef1dae80b405a7000cb60741b616d05b436ae8b6800aef03bc5ae8365ac2d745e74ae80000003e77ef00fde0f5d0b5d0f6f03d7c0eada05e000bdef003a7416babf8169d5d15d00bded5a01d3a07aaa0016da179d0ef8ef800000036e81f75dba0003b4eed7400074acd0756ba00d1d2d74006e83a5a5af80ee00a00e695d0140b783a73a074e7829a2de0f8003d003ab341d36e803d742da168074af80b685b43f03a5bc0745b41d280000ae8ebd740002be00dd2ba1d74074af8000a6800056e874ead7c000dba074eaba02d776d7005b6b74001d7bcb6f003d0179d29d5ef540281d1d0000fffbc03aae8b685bcb780001dd7403a2dbc16d3a002db680755d074ae85001ba0ae85a1d5b40bd4145b42bfb4074b54001d02d1c03e5b5d02ba169d000003743a5b780ae96d1c0e85e00e97dae0e16aba02db4000e95d28740b4ae8e9d6d0002be16d1ed3807a740074a680ae85b47b54bc0001eba03abc0741d1c056dd00ebde755d002daf80282da2815d0b68e9ef0e002ba00026876d74002dae803ab68a0756d0e8168073a75e034bc05f5d01d2ba2ba03416bba282d1b53a01d551d5551c005e0000c958acd857453aa0add00ea9ce94f9dd5743ab780016db69d374000b5d0747caf8007cbc000006d96816aba00d858006802da2dadba0000b54b6de00393ad7576d000746e8b6d0006c756bdaef0007f7aba000b56abb6a807140b5cbdeba03e05b43af074b68e05aae39b2d1ebd505b6828b4eb45aa28b568aa156a82d5b40005ab42f3e0e95d1a06e80d00028aebb400ae8168a2fb59681d1a3aba2f01e9a1c002b74e0a1d016ba1d038000
def x37 : List ℕ := [1783, 1531, 487, 383, 223, 127, 73, 61, 43, 37, 31, 19, 11, 7, 5, 17, 23, 137, 547]
def q37 : List (ℕ × ℕ) := [(1783, 1024), (1531, 1024), (487, 256), (127, 64), (73, 64), (43, 32)]
def h37 : ℕ := 0x6cac3740b4d01a0ad47d47c0b683e3b438b4ace83541d55af802ba0e8b4e97d740f5d02f3e70f5f000005a5bc06ef0029a16b7400557c3ebce9dd0001dd0e9780000178e8077c337805acb0755d00acdb057400f9782ba0e969797d0bd54001795d0b781695d03a7c1402d2d0002ba000b6b16de05a57457c000068eab74000005b063c2d36ac068365a015d0bcdd17b74b6d7457c5b7815d0bc74f802d6e80000f6fe00b56da2d0178eada00000000374dbde00361d2ba0516ba0505bcea81c5742dadd074a00754ba077850001f6d6d003ba8b7a801b3c02cd01d7c3be15b0b569a00003741d73dae8000059a05af87aa0ae805755ba003742d3d74380b6fae8001d02dae800005d5745ef6da0000f874b415d00dd068017c1ba15d0bceabe002be0dd16abe005745af5d002b60e8f8e805abeba0b685aabce8b4005a5b41dc6ca5ae5a0e001d001d7b41ede0a168f9682fbdd0f6d05a1d0002be00b4ae8534f83ab7815d15d0bc0000ae80bdb50d9bd50000075ed07b6d00a1695d0ae8ebd740000bc5ad6a8003aa3a5b40f416b7402dbed0015d00be9a0000366cae81d3df5d01a5b6f7be80000000dd01f0f2a8e8e87cae803aae80b403742d7400d95ce9ce8b7bae7000bcb43a500036af80e81d0ae8751403aaed00af815d15baa16ba2f001edea1ef7b5d002f002d745b780b6ba00074ab6bd74000ef0005eefae80005b57aba0015d0001ba2daa076de001d1da1adae80a0ed14b68a07b5d00d80b4bed742f3a01e802d0b6d01d2faae80701698007ae8615d3a0ab57ad7c2da00140ed14b68a2d755743807b5d01c2d2de0742ba0eaea00ee85e00005ae853680cd01a003aaeda001db40b4bc03741b7402f0016d0ae8a6b74003add00006e83342d7414574505b5ba0057556ba005aea83ad70005347b6da2d00000
def x38 : List ℕ := [8191, 6121, 3061, 1531, 487, 383, 223, 127, 73, 61, 43, 37, 31, 19, 11, 7, 5, 17, 23, 137, 547]
def q38 : List (ℕ × ℕ) := [(8191, 4096), (6121, 4096), (487, 256), (223, 128), (127, 64), (73, 64), (43, 32)]
def h38 : ℕ := 0x363aa1d57adba000cb0015f0acee96d059605741d000076cae86e8005675453403a72d85bd5d06683a3a341d2ba1c574000000add0703a576e805a6e877db403aae80a0016b74003a5ae852d2da2fea003ab680b6a9d39d00ae807ab5c2d00b4e0f79f82f000ae83a1797d00b4d0000aedb40f8e85bc5e2800ada9a015f5b400eb9b16ba0340a0e9d0ae8015b5a07c169c00dd0a06e96f00b5b05eb6ad00056caf8168e8e8bc57c7405bc00000b6802d3aa2ba01dadd000dae805e74e9d57400f6f02d740af85e5ae815d0e9d1d374000b682ba16ba05e5a003a743debd5d0015d007deda00bcbd45516de0ee0017ab5aa17aa82b5ea16d140015f2ba000015d3a0e96f03a5bc2d3a5ee85743800000e9d074074ae95d00001db5d00383dabc16d7405b55d17b800756f15d5b68774005f68b57b814002d74b5bd0b554003a5b4e82f168e9d000b79781f282d00bc01eb740e99a1f5b69780000dd07474b56802b60747c574a05b457c0bcae838bc0b4056c5f41696ba03a0000ae82d60d9b0ccd0c2ab55ea1ba2ba075eba001d70ae8755d05bc505e0f5d0005a557e1eda0b6f007a1d3805ae80e8e8eaba00fce8b685740f6a807aaa02de0ae83a005b402ba1695d5b5401d5b4002f05ae8074ee9d02d5005e3a2d3b80074ad48556c3a7414eeade028b4000d874b682ba00f7978f68b400b56f0b6805e0016d5745741f0015d00bce8056e82da1d280e8d80057c15b600dd743a015daf8007e85ae87405756f05bc02ba1d1ed16d0f8e96ad05b43aa8002806e86e9680f54036686dd00dba0057432580af83a75680756ba07aa0e1d5ebc0f800754e9f874ae80b6af001b0d1d057417abe05ada80e02ba3d50f801dda06e83da2ba2ba05742ba743eae800740f78bc2fb68074e0aeada00bce0002d3ab42d01d57401a5740b685e169d968f780b5683aa550380b4b4bd6ba00b5ef00001f2da02b742ba00ae85a3ab6d005abc7bc005a74179c5b456b5405ae82baa142d0ea9c5017aafa280003bc2da03a2d2b2b0f8178e96dea003a3a00d8e82c3a7c3801d69d07af816ad7fef000b4e83a3a02d39d3a0e9cbc07e001785f5682d5740747405bc5ab6803a5e0000b474af8af803d0e94015d0f78742fa3f0b785000e9d0bcf8700dd0afa815695be0000
def x39 : List ℕ := [61, 43, 37, 31, 19, 11, 7, 5, 17, 23, 137, 547]
def q39 : List (ℕ × ℕ) := [(61, 32), (43, 32), (37, 32), (7, 4)]
def h39 : ℕ := 0x122242445303c126c1a195b0e874090993283a680db50746e816ba2d07ae8756d740000e95af505b7807ae8179b66802dae8003e1d52d342f168d0015ba2d5f402ad0050702d5743af59a1fbe00e96f05740002ba7f6ba0002d36d003dab7805e6e8b6bd743d7402f5740ae82d5e5b7801df2d0000005a3e517aba0e9d574000178f9ede005740e8774e1695d05fc5b43f7a005abdef007bc53d6c000016ba03a3d740bede1541795c168bd696ba005a740001dd0015d0001d57403a740d8e874e6e96d74001b2d003d016681f5743b743aa03874745b680ae85740b474eeba00714002b75400395ba02e817bae801d6e807aeaba5b4005eb416805b681d000b5ba2d7c001d740b7ad5b5d0000e8ea8e95f07ae8ae83e15d0000bc6f82be15d2dae9c000f9405743dae802babe80000ea8e8f8e94f9400f979d574005743e3a5742805bc01d37400016be1d37456e8b79d5b5c00000adba015d06dd02b740ae85bc1edee80003e7474bc01d5ae800f80add2ba016d0756d02da00000ebdb4003a2f1d2a82fe1d07545b681d0280bccd074b6d74001ba0755ba0017daeada005bc05f540002da0e9d0f9d02f0002dbc07b5c5ab683db5d000b474ae803a5b6da000e80e9eda707b402d74000b5d05e5b56d752da1697a80000ae85ae80fdc02dab6a96ade000b685742ba168001d2f178002d3a5b6f00074f5d282da003a3e2d00f6f0005af874ebdae87545b403bb40dd1400005e5747b5d000a68037428000029e0a68756b6dd02baaed05340016f00002be15d00361d5a5d0032dba00a697c00ae943a0036680ef0aeadb40005755d0ae82dae80e8e814002bab6d7406682d01f2800052c66875dd000d1a5b5ba0003ba0037c1d074a1d2800b5d5aa00edb40550dd075f1d5000a2b740b781b2c01c2dbc5b42d0e9badd0001a1d3f5401d2ba1d0f5d5d000b6d0b415d156800ed4ebc00b456a73a00006815d64b1a01355f001a6e875dd00000d000
def h40 : ℕ := 0x242480909092244009208491048482580b161be19a01be0b0920248c126cce000009126c120612410b16a096009228916130df002cdba0012560920c48913140e8b2d341b600016352cc41a01a3a57c0d166f800742b36e0db305b02d1786da8ada81da02d6a049ad639d00dba0b5f06e8764d06e9d000dba2b74003ab4b4e83be16968b6ba0000b4ae81eadf6f05a00e7c05ae81c5a5e000db0b781b2b28ac74d82ba057c2d742d5740016da0e8b6da015d0002ba00774179d02dbc03a70015f0b5d0b5c056c000002b5343a2ba00b54e8347d6bbc01d6e807aeba00eaf2f000b6d703db40b400002d2d576800e95d5a05aae80b4f6d16d0ae87540039d1d57400f9681d3a16d0f5ed1c16f140bcab55d03a0ae83ab6d0057c0f5ed0501d3a800005adf01cbef01dae80505b47556ba00f6ba02d7407bca74b6f07f5da005aed00e1c00b6ff5dbc002d76f001d28000003f375416f0b4e02da747401c15b0f875ad80eb87cab40f8e870febdb68005e1dd00002ba6f001740ed7fce9ed1c001f5af7aba001d28ee8ae85ab400f68002b6e805b5f017ad340696db401f3b802f2f71c16ba755f00074dd03ad700ead74015d07ae8143a5a03dbc0b54002f3805aaa000056631952fae8000001d1a1653457780001f1f1a056582d465d0292c1b343a2e856f800015ba1d297405d14029add001de2a8acd0000659d36ba00005a00057c1d5745aebadf000000cb859596680036f81400b0680e8000000

set_option maxRecDepth 4096 in
private theorem c0 : (search [] 69 1151 1 1151 [] q0 (succProd x0) x0.prod none h0).isSome = true := by
  decide +kernel
set_option maxRecDepth 4096 in
private theorem c1 : (search [] 59 1003 1 1003 [] q1 (succProd x1) x1.prod none h1).isSome = true := by
  decide +kernel
set_option maxRecDepth 4096 in
private theorem c2 : (search [] 72 263 1 263 [547] q2 (succProd x2) x2.prod none h2).isSome = true := by
  decide +kernel
set_option maxRecDepth 4096 in
private theorem c3 : (search [(x1.prod, 1003, succProd x1, [], q1), (x2.prod, 263, succProd x2, [547], q2)] 68 132 1 132 [137, 547] q3 (succProd x3) x3.prod none h3).isSome = true := by
  decide +kernel
set_option maxRecDepth 4096 in
private theorem c4 : (search [] 62 992 1 992 [] q4 (succProd x4) x4.prod none h4).isSome = true := by
  decide +kernel
set_option maxRecDepth 4096 in
private theorem c5 : (search [] 48 905922 1 905922 [] q5 (succProd x5) x5.prod none h5).isSome = true := by
  decide +kernel
set_option maxRecDepth 4096 in
private theorem c6 : (search [(x5.prod, 905922, succProd x5, [], q5)] 48 93979 1 93979 [] q6 (succProd x6) x6.prod none h6).isSome = true := by
  decide +kernel
set_option maxRecDepth 4096 in
private theorem c7 : (search [(x4.prod, 992, succProd x4, [], q4), (x6.prod, 93979, succProd x6, [], q6)] 66 608 1 608 [] q7 (succProd x7) x7.prod none h7).isSome = true := by
  decide +kernel
set_option maxRecDepth 4096 in
private theorem c8 : (search [(x7.prod, 608, succProd x7, [], q7)] 74 83 1 83 [137, 547] q8 (succProd x8) x8.prod none h8).isSome = true := by
  decide +kernel
set_option maxRecDepth 4096 in
private theorem c9 : (search [(x0.prod, 1151, succProd x0, [], q0), (x3.prod, 132, succProd x3, [137, 547], q3), (x8.prod, 83, succProd x8, [137, 547], q8)] 57 42 1 42 [137, 547] q9 (succProd x9) x9.prod none h9).isSome = true := by
  decide +kernel
set_option maxRecDepth 4096 in
private theorem c10 : (search [] 57 131072 1 131072 [] q10 (succProd x10) x10.prod none h10).isSome = true := by
  decide +kernel
set_option maxRecDepth 4096 in
private theorem c11 : (search [] 51 1829 1 1829 [] q11 (succProd x11) x11.prod none h11).isSome = true := by
  decide +kernel
set_option maxRecDepth 4096 in
private theorem c12 : (search [] 44 262112 1 262112 [] q12 (succProd x12) x12.prod none h12).isSome = true := by
  decide +kernel
set_option maxRecDepth 4096 in
private theorem c13 : (search [(x12.prod, 262112, succProd x12, [], q12)] 57 3968 1 3968 [] q13 (succProd x13) x13.prod none h13).isSome = true := by
  decide +kernel
set_option maxRecDepth 4096 in
private theorem c14 : (search [(x13.prod, 3968, succProd x13, [], q13)] 65 1741 1 1741 [] q14 (succProd x14) x14.prod none h14).isSome = true := by
  decide +kernel
set_option maxRecDepth 4096 in
private theorem c15 : (search [(x10.prod, 131072, succProd x10, [], q10), (x11.prod, 1829, succProd x11, [], q11), (x14.prod, 1741, succProd x14, [], q14)] 61 80 1 80 [137, 547] q15 (succProd x15) x15.prod none h15).isSome = true := by
  decide +kernel
set_option maxRecDepth 4096 in
private theorem c16 : (search [(x15.prod, 80, succProd x15, [137, 547], q15)] 72 48 1 48 [137, 547] q16 (succProd x16) x16.prod none h16).isSome = true := by
  decide +kernel
set_option maxRecDepth 4096 in
private theorem c17 : (search [] 65 4333 1 4333 [] q17 (succProd x17) x17.prod none h17).isSome = true := by
  decide +kernel
set_option maxRecDepth 4096 in
private theorem c18 : (search [(x17.prod, 4333, succProd x17, [], q17)] 71 1263 1 1263 [] q18 (succProd x18) x18.prod none h18).isSome = true := by
  decide +kernel
set_option maxRecDepth 4096 in
private theorem c19 : (search [] 58 6122 1 6122 [] q19 (succProd x19) x19.prod none h19).isSome = true := by
  decide +kernel
set_option maxRecDepth 4096 in
private theorem c20 : (search [(x18.prod, 1263, succProd x18, [], q18), (x19.prod, 6122, succProd x19, [], q19)] 74 343 1 343 [547] q20 (succProd x20) x20.prod none h20).isSome = true := by
  decide +kernel
set_option maxRecDepth 4096 in
private theorem c21 : (search [] 56 2504 1 2504 [] q21 (succProd x21) x21.prod none h21).isSome = true := by
  decide +kernel
set_option maxRecDepth 4096 in
private theorem c22 : (search [] 68 488 1 488 [547] q22 (succProd x22) x22.prod none h22).isSome = true := by
  decide +kernel
set_option maxRecDepth 4096 in
private theorem c23 : (search [(x21.prod, 2504, succProd x21, [], q21), (x22.prod, 488, succProd x22, [547], q22)] 65 314 1 314 [547] q23 (succProd x23) x23.prod none h23).isSome = true := by
  decide +kernel
set_option maxRecDepth 4096 in
private theorem c24 : (search [(x20.prod, 343, succProd x20, [547], q20), (x23.prod, 314, succProd x23, [547], q23)] 71 104 1 104 [137, 547] q24 (succProd x24) x24.prod none h24).isSome = true := by
  decide +kernel
set_option maxRecDepth 4096 in
private theorem c25 : (search [] 62 49439 1 49439 [] q25 (succProd x25) x25.prod none h25).isSome = true := by
  decide +kernel
set_option maxRecDepth 4096 in
private theorem c26 : (search [] 51 262112 1 262112 [] q26 (succProd x26) x26.prod none h26).isSome = true := by
  decide +kernel
set_option maxRecDepth 4096 in
private theorem c27 : (search [] 54 524288 1 524288 [] q27 (succProd x27) x27.prod none h27).isSome = true := by
  decide +kernel
set_option maxRecDepth 4096 in
private theorem c28 : (search [(x26.prod, 262112, succProd x26, [], q26), (x27.prod, 524288, succProd x27, [], q27)] 63 3131 1 3131 [] q28 (succProd x28) x28.prod none h28).isSome = true := by
  decide +kernel
set_option maxRecDepth 4096 in
private theorem c29 : (search [] 52 118535 1 118535 [] q29 (succProd x29) x29.prod none h29).isSome = true := by
  decide +kernel
set_option maxRecDepth 4096 in
private theorem c30 : (search [(x29.prod, 118535, succProd x29, [], q29)] 76 314 1 314 [547] q30 (succProd x30) x30.prod none h30).isSome = true := by
  decide +kernel
set_option maxRecDepth 4096 in
private theorem c31 : (search [(x16.prod, 48, succProd x16, [137, 547], q16), (x24.prod, 104, succProd x24, [137, 547], q24), (x25.prod, 49439, succProd x25, [], q25), (x28.prod, 3131, succProd x28, [], q28), (x30.prod, 314, succProd x30, [547], q30)] 74 44 1 44 [137, 547] q31 (succProd x31) x31.prod none h31).isSome = true := by
  decide +kernel
set_option maxRecDepth 4096 in
private theorem c32 : (search [(x31.prod, 44, succProd x31, [137, 547], q31)] 69 32 1 32 [137, 547] q32 (succProd x32) x32.prod none h32).isSome = true := by
  decide +kernel
set_option maxRecDepth 4096 in
private theorem c33 : (search [(x9.prod, 42, succProd x9, [137, 547], q9), (x32.prod, 32, succProd x32, [137, 547], q32)] 68 14 1 14 [17, 23, 137, 547] q33 (succProd x33) x33.prod none h33).isSome = true := by
  decide +kernel
set_option maxRecDepth 4096 in
private theorem c34 : (search [] 60 91 1 91 [137, 547] q34 (succProd x34) x34.prod none h34).isSome = true := by
  decide +kernel
set_option maxRecDepth 4096 in
private theorem c35 : (search [] 63 3090 1 3090 [] q35 (succProd x35) x35.prod none h35).isSome = true := by
  decide +kernel
set_option maxRecDepth 4096 in
private theorem c36 : (search [] 62 192 1 192 [547] q36 (succProd x36) x36.prod none h36).isSome = true := by
  decide +kernel
set_option maxRecDepth 4096 in
private theorem c37 : (search [] 62 3960 1 3960 [] q37 (succProd x37) x37.prod none h37).isSome = true := by
  decide +kernel
set_option maxRecDepth 4096 in
private theorem c38 : (search [] 63 8192 1 8192 [] q38 (succProd x38) x38.prod none h38).isSome = true := by
  decide +kernel
set_option maxRecDepth 4096 in
private theorem c39 : (search [(x36.prod, 192, succProd x36, [547], q36), (x37.prod, 3960, succProd x37, [], q37), (x38.prod, 8192, succProd x38, [], q38)] 76 62 1 62 [137, 547] q39 (succProd x39) x39.prod none h39).isSome = true := by
  decide +kernel
set_option maxRecDepth 4096 in
private theorem c40 : (search [(x33.prod, 14, succProd x33, [17, 23, 137, 547], q33), (x34.prod, 91, succProd x34, [137, 547], q34), (x35.prod, 3090, succProd x35, [], q35), (x39.prod, 62, succProd x39, [137, 547], q39)] 93 3 1 3 xRoot [] (succProd xRoot) xRoot.prod none h40).isSome = true := by
  decide +kernel

set_option maxRecDepth 4096 in
theorem root_false {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    ∀ X, Inv P X 3 xRoot [] (succProd xRoot) xRoot.prod → False := by
  have d0 : ∀ X, Inv P X 1151 [] q0 (succProd x0) x0.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ c0
  have d1 : ∀ X, Inv P X 1003 [] q1 (succProd x1) x1.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ c1
  have d2 : ∀ X, Inv P X 263 [547] q2 (succProd x2) x2.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ c2
  have d3 : ∀ X, Inv P X 132 [137, 547] q3 (succProd x3) x3.prod → False :=
    chunk_sound C _ (fun Pi N S F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩
      · exact d1
      · exact d2
      ) _ _ _ _ _ _ _ c3
  have d4 : ∀ X, Inv P X 992 [] q4 (succProd x4) x4.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ c4
  have d5 : ∀ X, Inv P X 905922 [] q5 (succProd x5) x5.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ c5
  have d6 : ∀ X, Inv P X 93979 [] q6 (succProd x6) x6.prod → False :=
    chunk_sound C _ (fun Pi N S F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl⟩
      · exact d5
      ) _ _ _ _ _ _ _ c6
  have d7 : ∀ X, Inv P X 608 [] q7 (succProd x7) x7.prod → False :=
    chunk_sound C _ (fun Pi N S F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩
      · exact d4
      · exact d6
      ) _ _ _ _ _ _ _ c7
  have d8 : ∀ X, Inv P X 83 [137, 547] q8 (succProd x8) x8.prod → False :=
    chunk_sound C _ (fun Pi N S F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl⟩
      · exact d7
      ) _ _ _ _ _ _ _ c8
  have d9 : ∀ X, Inv P X 42 [137, 547] q9 (succProd x9) x9.prod → False :=
    chunk_sound C _ (fun Pi N S F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩
      · exact d0
      · exact d3
      · exact d8
      ) _ _ _ _ _ _ _ c9
  have d10 : ∀ X, Inv P X 131072 [] q10 (succProd x10) x10.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ c10
  have d11 : ∀ X, Inv P X 1829 [] q11 (succProd x11) x11.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ c11
  have d12 : ∀ X, Inv P X 262112 [] q12 (succProd x12) x12.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ c12
  have d13 : ∀ X, Inv P X 3968 [] q13 (succProd x13) x13.prod → False :=
    chunk_sound C _ (fun Pi N S F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl⟩
      · exact d12
      ) _ _ _ _ _ _ _ c13
  have d14 : ∀ X, Inv P X 1741 [] q14 (succProd x14) x14.prod → False :=
    chunk_sound C _ (fun Pi N S F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl⟩
      · exact d13
      ) _ _ _ _ _ _ _ c14
  have d15 : ∀ X, Inv P X 80 [137, 547] q15 (succProd x15) x15.prod → False :=
    chunk_sound C _ (fun Pi N S F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩
      · exact d10
      · exact d11
      · exact d14
      ) _ _ _ _ _ _ _ c15
  have d16 : ∀ X, Inv P X 48 [137, 547] q16 (succProd x16) x16.prod → False :=
    chunk_sound C _ (fun Pi N S F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl⟩
      · exact d15
      ) _ _ _ _ _ _ _ c16
  have d17 : ∀ X, Inv P X 4333 [] q17 (succProd x17) x17.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ c17
  have d18 : ∀ X, Inv P X 1263 [] q18 (succProd x18) x18.prod → False :=
    chunk_sound C _ (fun Pi N S F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl⟩
      · exact d17
      ) _ _ _ _ _ _ _ c18
  have d19 : ∀ X, Inv P X 6122 [] q19 (succProd x19) x19.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ c19
  have d20 : ∀ X, Inv P X 343 [547] q20 (succProd x20) x20.prod → False :=
    chunk_sound C _ (fun Pi N S F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩
      · exact d18
      · exact d19
      ) _ _ _ _ _ _ _ c20
  have d21 : ∀ X, Inv P X 2504 [] q21 (succProd x21) x21.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ c21
  have d22 : ∀ X, Inv P X 488 [547] q22 (succProd x22) x22.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ c22
  have d23 : ∀ X, Inv P X 314 [547] q23 (succProd x23) x23.prod → False :=
    chunk_sound C _ (fun Pi N S F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩
      · exact d21
      · exact d22
      ) _ _ _ _ _ _ _ c23
  have d24 : ∀ X, Inv P X 104 [137, 547] q24 (succProd x24) x24.prod → False :=
    chunk_sound C _ (fun Pi N S F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩
      · exact d20
      · exact d23
      ) _ _ _ _ _ _ _ c24
  have d25 : ∀ X, Inv P X 49439 [] q25 (succProd x25) x25.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ c25
  have d26 : ∀ X, Inv P X 262112 [] q26 (succProd x26) x26.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ c26
  have d27 : ∀ X, Inv P X 524288 [] q27 (succProd x27) x27.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ c27
  have d28 : ∀ X, Inv P X 3131 [] q28 (succProd x28) x28.prod → False :=
    chunk_sound C _ (fun Pi N S F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩
      · exact d26
      · exact d27
      ) _ _ _ _ _ _ _ c28
  have d29 : ∀ X, Inv P X 118535 [] q29 (succProd x29) x29.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ c29
  have d30 : ∀ X, Inv P X 314 [547] q30 (succProd x30) x30.prod → False :=
    chunk_sound C _ (fun Pi N S F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl⟩
      · exact d29
      ) _ _ _ _ _ _ _ c30
  have d31 : ∀ X, Inv P X 44 [137, 547] q31 (succProd x31) x31.prod → False :=
    chunk_sound C _ (fun Pi N S F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩
      · exact d16
      · exact d24
      · exact d25
      · exact d28
      · exact d30
      ) _ _ _ _ _ _ _ c31
  have d32 : ∀ X, Inv P X 32 [137, 547] q32 (succProd x32) x32.prod → False :=
    chunk_sound C _ (fun Pi N S F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl⟩
      · exact d31
      ) _ _ _ _ _ _ _ c32
  have d33 : ∀ X, Inv P X 14 [17, 23, 137, 547] q33 (succProd x33) x33.prod → False :=
    chunk_sound C _ (fun Pi N S F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩
      · exact d9
      · exact d32
      ) _ _ _ _ _ _ _ c33
  have d34 : ∀ X, Inv P X 91 [137, 547] q34 (succProd x34) x34.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ c34
  have d35 : ∀ X, Inv P X 3090 [] q35 (succProd x35) x35.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ c35
  have d36 : ∀ X, Inv P X 192 [547] q36 (succProd x36) x36.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ c36
  have d37 : ∀ X, Inv P X 3960 [] q37 (succProd x37) x37.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ c37
  have d38 : ∀ X, Inv P X 8192 [] q38 (succProd x38) x38.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ c38
  have d39 : ∀ X, Inv P X 62 [137, 547] q39 (succProd x39) x39.prod → False :=
    chunk_sound C _ (fun Pi N S F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩
      · exact d36
      · exact d37
      · exact d38
      ) _ _ _ _ _ _ _ c39
  have d40 : ∀ X, Inv P X 3 xRoot [] (succProd xRoot) xRoot.prod → False :=
    chunk_sound C _ (fun Pi N S F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩
      · exact d33
      · exact d34
      · exact d35
      · exact d39
      ) _ _ _ _ _ _ _ c40
  exact d40


-- Section 9. The step.

theorem step_proof : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R2_H2_R1.H2 := by
  intro a P ha262 hcls hP3 hsub hcons hled E
  have hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2 := fun p hp => ⟨(hP3 p hp).1, (hP3 p hp).2.1⟩
  have h3P : 3 ∉ P := fun h => (hP3 3 h).2.2 rfl
  have hm : 64 ≤ a := by omega
  have E' : (2 ^ a + 1) * (1 + 3 ^ 7) * ∏ p ∈ P, (p + 1) = 2 ^ (a + 1) * 3 ^ 7 * ∏ p ∈ P, p := by
    have e1 : (1 + 3 ^ 7 : ℕ) = 2188 := by norm_num
    have e2 : (3 ^ 7 : ℕ) = 2187 := by norm_num
    rw [e1, e2]
    exact E
  have hn3 : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, _, S3, _, -, S6, _, _⟩ :=
    facts hP (prime_dvd_prime_pow (z := 3) (e := 7) (by norm_num)) E'
  have h17P : 17 ∈ P := hsub (by decide)
  have h23P : 23 ∈ P := hsub (by decide)
  have h137P : 137 ∈ P := hsub (by decide)
  have h547P : 547 ∈ P := hsub (by decide)
  have C : Ctx P a :=
    { hP := hP
      hz := h3P
      E := E
      s1 := fun c hc hc2 hcz p hp hd => S1 c hc hc2 (hn3 hcz) p hp hd
      s3 := fun c hc hc2 hcz p hp p' hp' hd hd' => S3 c hc hc2 (hn3 hcz) p hp p' hp' hd hd'
      s6 := fun c hc hc2 hcz p hp => S6 c hc hc2 (hn3 hcz) p hp
      hc547 := fun p hp => (hcons p hp).2
      hc17 := fun p hp => (hcons p hp).1
      led := hled
      hm := hm }
  refine root_false C xRoot (inv_root (fun x hx => ?_) (by decide) (by decide) (fun p hp hp3 => ?_))
  · simp only [xRoot, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  · have hpp := (hP p hp).1
    have hp2 := (hP p hp).2
    interval_cases p <;> first | exact absurd rfl hp2 | exact absurd hpp (by norm_num)

end OMA.P_Erdos1052_W2_H2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R2_H2_R1.H2 := by
  exact OMA.P_Erdos1052_W2_H2.step_proof
