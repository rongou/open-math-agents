import FormalConjectures.Wikipedia.RegularPrimes
import Mathlib
/- Adapted from Brasca et al.,KummerCriterion (d6f2d561) and flt-regular (44c57d47),Apache-2.0. -/
namespace SReg.Cert
abbrev V:=List ℤ
def ev {R: Type*} [CommRing R] (x: R) : V → R
| [] => 0
| a :: b => a + x * ev x b
def add: V → V → V
| [],b => b
| a,[] => a
| a::as',b::bs => (a+b)::add as' bs
def scale (n: ℤ) (a: V):=a.map (n * ·)
def rot (a: V):=a.getLastD 0 :: a.dropLast
def rotN: ℕ → V → V
| 0,a => a
| k+1,a => rot (rotN k a)
def shift (k: ℕ) (a: V):=a.drop (a.length-k) ++ a.take (a.length-k)
namespace Speed
def act (k: ℕ) (a: V) : V → V
| [] => scale 0 a
| c::cs => add (scale c a) ((if k ≤ (act k a cs).length then shift k (act k a cs) else rotN k (act k a cs)))
def initV (p: ℕ) : V:=1 :: List.replicate (p-1) 0
end Speed
namespace Pack
def target (p n: ℕ) (c: ℤ):=add [n] (List.replicate p c)
end Pack
def valM (m : ℕ) (x : ℤ) : V → ℤ
| [] => 0
| a::b => (a+x*valM m x b)%m
lemma valM_eq (m : ℕ) (x : ℤ) (b : V) : (valM m x b : ZMod m) = ev (x : ZMod m) b:=by
  induction b with
  | nil => simp [valM,ev]
  | cons a b ih => simp [valM,ev,ZMod.intCast_mod,ih]
def prodM (m : ℕ) (x : ℤ) (b : V) : ℕ → ℤ
| 0 => 1
| k+1 => (prodM m x b k * valM m (x^(k+1)%m) b)%m
lemma prodM_eq (m : ℕ) (x : ℤ) (b : V) (k : ℕ) : (prodM m x b k : ZMod m) = ∏ i ∈ Finset.range k, ev ((x:ZMod m)^(i+1)) b:=by
  induction k with
  | zero => simp [prodM]
  | succ k ih => simp [prodM,Finset.prod_range_succ,ZMod.intCast_mod,valM_eq,ih]
lemma prodM_sound (m : ℕ) (x : ℤ) (a b : V) (k : ℕ) (h : prodM m x b k = valM m x a) : ∏ i ∈ Finset.range k, ev ((x:ZMod m)^(i+1)) b = ev (x:ZMod m) a:=by
  rw [← prodM_eq,← valM_eq,h]
lemma rootM_sound (m p : ℕ) (x : ℤ) (h : x^p%m = 1) : (x:ZMod m)^p=1:=by
  simpa [ZMod.intCast_mod] using congrArg (fun u:ℤ => (u:ZMod m)) h
namespace OneTable
def good (p N: ℕ) (b: V) : Bool :=
  let n:=N^2
  let c: ℤ:=(b.sum^(p-1)-n)/p
  let B: ℤ:=b.sum^(p-1)+2
  let M: ℕ:=(b.sum.toNat^(p-1)+2)^p-1
  decide (0 < N ∧ Speed.act (p-1) (Speed.initV p) b = Speed.act 1 (Speed.initV p) b ∧
    1 < B ∧ (M: ℤ) = B^p-1 ∧ B^p%(M:ℤ)=1 ∧ b.all (fun x => decide (0 ≤ x)) = true ∧
    (Pack.target p n c).length=p ∧ (Pack.target p n c).all (fun x => decide (0 ≤ x ∧ x < B-1)) = true ∧
    b.sum^(p-1) < B-1 ∧ prodM M B b (p-1) = valM M B (Pack.target p n c))
abbrev Row:=ℕ × ℕ × ℕ
def covers (rs: List Row) (q n: ℕ) : Bool:=rs.any fun r => decide (q ∣ r.1 ∧ r.1 ≤ n)
end OneTable
end SReg.Cert
section
namespace SReg.Cert.OneTable
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def digits (r w: ℕ) : ℕ → List ℤ | 0 => [] | n+1 => (w % r: ℕ) :: digits r (w/r) n
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def unpack (p: ℕ) (z: ℕ × ℕ × ℕ) : V:=let a:=digits z.2.1 z.2.2 ((p+1)/2); a ++ a.tail.reverse
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def rows17: List (ℕ × ℕ × ℕ):=[(16,3,19558),(17,5,20499)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def rows19: List (ℕ × ℕ × ℕ):=[(19,5,9663875),(37,3,7655),(113,2,468)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def rows23: List (ℕ × ℕ × ℕ):=[(23,3,226354),(47,3,239477),(137,2,13),(139,2,3721),(229,2,121),(277,2,3639),(367,3,205691),(461,3,262802),(599,4,9864539),(643,3,377985),(691,3,272011),(827,2,152),(829,3,264001)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def g0: List (ℕ × ℕ × ℕ):=[(16384,3,2),(289,3,7200696),(29,3,7174459),(1681,2,4270)]
def g4: List (ℕ × ℕ × ℕ):=[(59,3,22964),(24649,5,28991206275),(173,2,16374),(233,3,2311704)]
def g8: List (ℕ × ℕ × ℕ):=[(347,3,7234230),(349,2,12372),(463,3,7176560),(521,2,12141)]
def g12: List (ℕ × ℕ × ℕ):=[(523,2,26368),(811,2,9220),(929,4,89501695),(1103,3,373)]
def g16: List (ℕ × ℕ × ℕ):=[(1217,4,1051371860),(1277,2,552),(1451,3,816087),(1567,3,9116)]
def g20: List (ℕ × ℕ × ℕ):=[(1741,3,7351516),(1913,3,6620952),(1973,2,1591),(2029,3,6643336)]
def g24: List (ℕ × ℕ × ℕ):=[(2087,8,638131039743),(2089,130,51176593992425211511218886892660),(2203,2,26367),(2377,108,3171607230800439942276066763644)]
def g28: List (ℕ × ℕ × ℕ):=[(2437,28,7001588152067453587),(2551,3,7173894),(2609,5,30209960155),(2843,3,6704248)]
def g32: List (ℕ × ℕ × ℕ):=[(2957,2,8338),(3191,3,11961831),(3307,770,604384992054794675368454664440121281669),(3539,3,7054636)]
def g36: List (ℕ × ℕ × ℕ):=[(3769,2,8964),(3943,4,446273948),(4001,3,88826),(4003,301,15082159927821896754079986326417105782)]
def g40: List (ℕ × ℕ × ℕ):=[(4177,6,437708189),(4349,3,7194215),(4409,2,21804),(4523,3,11958149)]
def g44: List (ℕ × ℕ × ℕ):=[(4583,3,11426719),(4639,5,23131835905),(4813,3,262808),(4871,4,732259328)]
def g48: List (ℕ × ℕ × ℕ):=[(4931,4,374964583),(4987,27,2953994540486926779315),(5279,3,7338559),(5393,3,6979861)]
def g52: List (ℕ × ℕ × ℕ):=[(5569,2,8268),(5683,2,10257),(5741,3,10185952),(5743,2,25369)]
def g56: List (ℕ × ℕ × ℕ):=[(5801,2,24663),(5857,3,2385648),(6089,3,7292570),(6091,3,12173971)]
def g60: List (ℕ × ℕ × ℕ):=[(6263,3,9329606),(6323,2,4593),(6379,3,7331260),(6553,3,7891654)]
def g64: List (ℕ × ℕ × ℕ):=[(6959,3,2311697),(6961,47,5941141837020322629479),(7019,2,24476),(7193,3,10894810)]
def g68: List (ℕ × ℕ × ℕ):=[(7307,3,7708188),(7309,4,711026075),(7481,3,7224727),(7541,5,14258719)]
def g72: List (ℕ × ℕ × ℕ):=[(7829,4,984245333),(8179,3,13557199),(8237,3,5396450),(8293,3,8768698)]
def g76: List (ℕ × ℕ × ℕ):=[(8353,6,454076403120),(8467,3,7239579),(8527,2,15031),(8641,10,11223445678889)]
def g80: List (ℕ × ℕ × ℕ):=[(8699,2,15531),(8933,3,4022932),(9049,3,10546779),(9221,2,14573)]
def g84: List (ℕ × ℕ × ℕ):=[(9281,4,1068061776),(9337,3,803452),(9397,3,7174767),(9511,3,12101774)]
def g88: List (ℕ × ℕ × ℕ):=[(9629,3,737372),(9743,2,5643),(9803,3,7724365),(9859,3,7196242)]
def g92: List (ℕ × ℕ × ℕ):=[(10091,2,5724),(10093,2,1874),(10151,2,16192),(10267,2,21779)]
def g96: List (ℕ × ℕ × ℕ):=[(10499,3,8531041),(10613,2,4871),(10729,4,568759959),(10789,3,5042502)]
def g100: List (ℕ × ℕ × ℕ):=[(10847,4,5593707),(10903,3,6397340),(11251,3,7240098),(11311,3,916869)]
def g104: List (ℕ × ℕ × ℕ):=[(11369,3,13758373),(11483,11,4173764299558623),(11657,4,631085682),(11717,4,447400617)]
def g108: List (ℕ × ℕ × ℕ):=[(11831,3,6577169),(11833,9,23481712487996),(12007,3,4989752),(12239,33,60307985092428724958)]
def g112: List (ℕ × ℕ × ℕ):=[(12413,2,6737),(12527,3,2476511),(12703,3,3801127),(13049,2,13837)]
def g116: List (ℕ × ℕ × ℕ):=[(13109,8,35104588636744),(13339,3,7408004),(13397,3,12215841),(13399,79,9639560122746798763412999)]
def g120: List (ℕ × ℕ × ℕ):=[(13457,4,451484330),(13513,3,3967564),(13687,3,7324870),(13921,3,7766405)]
def g124: List (ℕ × ℕ × ℕ):=[(14153,5,24106422626),(14327,2,855),(14557,4,732355320),(14731,3,7030272)]
def g128: List (ℕ × ℕ × ℕ):=[(15137,3,8687854),(15139,4,999973957),(15313,2,14602),(15427,4,177621845)]
def g132: List (ℕ × ℕ × ℕ):=[(15601,4,631937436),(15661,2,9903),(16007,4,430294378),(16067,2,838)]
def g136: List (ℕ × ℕ × ℕ):=[(16183,3,6708784),(16529,12,15289479823158866),(16703,43,1803960401901389271781),(16763,3,7351875)]
def g140: List (ℕ × ℕ × ℕ):=[(16879,3,790594),(16937,5,28981440625),(16993,3,69623),(17053,3,13630365)]
def g144: List (ℕ × ℕ × ℕ):=[(17167,3,8765523),(17341,3,10125929),(17401,2,4760),(17573,3,7368849)]
def g148: List (ℕ × ℕ × ℕ):=[(17747,3,8749744),(17749,3,4499463),(17807,3,5918305),(17863,3,7504447)]
def g152: List (ℕ × ℕ × ℕ):=[(17921,3,12459420),(17923,22,310415998811885294),(17981,3,7728713),(18097,3,11937631)]
def g156: List (ℕ × ℕ × ℕ):=[(18211,2,7306),(18269,3,8749057),(18329,4,358487385),(18443,3,11938486)]
def g160: List (ℕ × ℕ × ℕ):=[(18503,3,5823234),(18617,3,768736),(18793,2,7593),(19081,2,5659)]
def g164: List (ℕ × ℕ × ℕ):=[(19139,3,10915222),(19141,3,7177127),(19373,4,324179286),(19429,3,200031)]
def g168: List (ℕ × ℕ × ℕ):=[(19489,5,29223547000),(19603,2,10066),(19661,4,632923816),(19777,3,7357810)]
def g172: List (ℕ × ℕ × ℕ):=[(20011,4,989526776),(20183,2,10165),(20357,3,14258074),(20359,3,7136787)]
def g176: List (ℕ × ℕ × ℕ):=[(20533,3,4969838),(20707,3,8780923),(20879,3,2411905),(20939,3,11780263)]
def g180: List (ℕ × ℕ × ℕ):=[(21169,3,6942361),(21227,2,1730),(21401,10,11123456678789),(21517,4,427207320)]
def g184: List (ℕ × ℕ × ℕ):=[(21577,3,731561),(21751,17,10564446784984910),(22039,11,3771325114995),(22157,2,13135)]
def g188: List (ℕ × ℕ × ℕ):=[(22271,12,1689206190899),(22273,3,2489726),(22447,3,6641067),(22619,3,8769013)]
def g192: List (ℕ × ℕ × ℕ):=[(22621,2,15081),(22679,3,7109031),(22853,4,1073736337),(23027,3,3436762)]
def g196: List (ℕ × ℕ × ℕ):=[(23143,3,5381224),(23201,3,10360992),(23431,4,22391529),(23549,2,10946)]
def g200: List (ℕ × ℕ × ℕ):=[(23663,3,7889599),(24071,3,5562606),(24359,4,732867496),(24419,3,8830067)]
def g204: List (ℕ × ℕ × ℕ):=[(24533,11,3768988589871),(24593,3,7141413),(24709,9,205572913327503),(24767,4,353737325)]
def g208: List (ℕ × ℕ × ℕ):=[(25057,3,7413866)]
def u0:=g0++g4
def u1:=g8++g12
def u2:=g16++g20
def u3:=g24++g28
def u4:=g32++g36
def u5:=g40++g44
def u6:=g48++g52
def u7:=g56++g60
def u8:=g64++g68
def u9:=g72++g76
def u10:=g80++g84
def u11:=g88++g92
def u12:=g96++g100
def u13:=g104++g108
def u14:=g112++g116
def u15:=g120++g124
def u16:=g128++g132
def u17:=g136++g140
def u18:=g144++g148
def u19:=g152++g156
def u20:=g160++g164
def u21:=g168++g172
def u22:=g176++g180
def u23:=g184++g188
def u24:=g192++g196
def u25:=g200++g204
def u26:=u0++u1
def u27:=u2++u3
def u28:=u4++u5
def u29:=u6++u7
def u30:=u8++u9
def u31:=u10++u11
def u32:=u12++u13
def u33:=u14++u15
def u34:=u16++u17
def u35:=u18++u19
def u36:=u20++u21
def u37:=u22++u23
def u38:=u24++u25
def u39:=u26++u27
def u40:=u28++u29
def u41:=u30++u31
def u42:=u32++u33
def u43:=u34++u35
def u44:=u36++u37
def u45:=u38++g208
def u46:=u39++u40
def u47:=u41++u42
def u48:=u43++u44
def u49:=u46++u47
def u50:=u48++u45
def u51:=u49++u50
def rows29:=u51
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
abbrev R31s:=List (ℕ × ℕ × ℕ)
def c0: R31s:=[(32,2,15932),(125,9,322140808376),(31,3,21483994),(50653,2,5223)]
def c4: R31s:=[(61,37,9526826812918556590350),(311,3,21347033),(373,3,35281777),(433,3,23117319)]
def c8: R31s:=[(557,5,32045918099),(619,6,2818485283464),(683,3,19906922),(743,2,4163)]
def c12: R31s:=[(929,2,81),(991,2,1034),(1117,5,144948241405),(1301,2,1556)]
def c16: R31s:=[(1303,2,32503),(1427,4,2576971416),(1487,2,40158),(1489,3,21936946)]
def c20: R31s:=[(1549,8,276438647906888),(1613,2,4611),(1861,3,19929373),(2293,2,5669)]
def c24: R31s:=[(2357,3,12607685),(2417,13,665062943753198263),(2543,76,1238403022331401874780711242556),(2729,3,37292386)]
def c28: R31s:=[(2789,4,2867500372),(2791,50,1525230423401383847231755000),(2851,5,152524410150),(3037,2,63459)]
def c32: R31s:=[(3163,2,2312),(3347,12,184873647998365632),(3533,3,19218170),(3659,3,23304342)]
def c36: R31s:=[(3719,2,25187),(3907,3,6817162),(3967,4,4290401616),(4091,2,9253)]
def c40: R31s:=[(4093,3,35784788),(4153,2,6171),(4217,3,7243343),(4339,3,23031421)]
def c44: R31s:=[(4463,49,489334720729433252745175),(4649,3,19889662),(4651,3,1248886),(5021,65,101508965170556196468728646575)]
def c48: R31s:=[(5023,2,51606),(5147,3,26102216),(5209,6,2820672197965),(5333,3,2430578)]
def c52: R31s:=[(5393,3,204482),(5519,2,4401),(5581,2,27084),(5641,2,54499)]
def c56: R31s:=[(5827,3,16475510),(5953,14,920522759387783),(6199,3,22115552),(6263,3,26280072)]
def c60: R31s:=[(6323,17,48481632575649637984),(6449,3,22054071),(6571,4,2590582234),(6883,3,28150738)]
def c64: R31s:=[(7069,2,4172),(7129,3,27899936),(7193,3,15146351),(7253,3,21531387)]
def c68: R31s:=[(7687,3,16827845),(7873,4,2930087252),(7937,3,22230032),(8059,3,20374455)]
def c72: R31s:=[(8123,6,449473283),(8369,3,35924272),(8431,11,38006367640624),(8681,3,19315641)]
def c76: R31s:=[(8741,3,23650129),(8803,2,54317),(8867,3,199390),(8929,3,20994440)]
def c80: R31s:=[(9239,4,1499026583),(9547,3,6111487),(9733,3,38230189),(9857,12,183473820192429084)]
def c84: R31s:=[(9859,3,16745497),(10169,2,26848),(10477,2,53459),(10601,3,7097881)]
def c88: R31s:=[(10663,3,20813286),(10789,4,2522243419),(10973,3,37709549),(11159,3,25779505)]
def c92: R31s:=[(11161,3,19849979),(11471,3,21582501),(11593,3,14591993),(11657,2,24045)]
def c96: R31s:=[(11717,4,1440127270),(11719,2,278),(11779,28,196036174356144674159),(11903,5,151061894526)]
def c100: R31s:=[(12277,4,2506713635),(12401,3,21368323),(12647,3,11406262),(12959,2,13347)]
def c104: R31s:=[(13267,4,1688311447),(13331,3,38056077),(13577,4,1427548863),(13763,3,14535896)]
def c108: R31s:=[(14011,3,7429684),(14197,3,40684668),(14321,2,33836),(14323,4,1365596827)]
def c112: R31s:=[(14447,3,22913563),(14633,3,9373126),(14879,3,41193237),(15313,3,35104465)]
def c116: R31s:=[(15377,29,249927256010809998674867),(15439,3,1879453),(15749,3,26365442),(15809,3,42170110)]
def c120: R31s:=[(16057,3,19773676),(16183,2,22926),(16369,3,36573939),(16493,3,21494905)]
def c124: R31s:=[(16553,2,26552),(16741,2,29943),(16927,10,9877666543210000),(16987,3,42778452)]
def c128: R31s:=[(17299,3,20992565),(17359,3,31090051),(17483,14,916182463773891),(17609,4,3148436753)]
def c132: R31s:=[(17669,2,25976),(17981,3,42434106),(18041,4,1447645479),(18043,5,1527933598)]
def c136: R31s:=[(18229,3,43044133),(18289,3,26293435),(18353,3,21632630),(18413,3,11979292)]
def c140: R31s:=[(18539,3,37643856),(18661,3,16661559),(18787,19,288394434933731503234),(18911,5,151303694530)]
def c144: R31s:=[(18973,3,42309328),(19157,4,354043),(19219,2,30677),(19469,3,23301740)]
def c148: R31s:=[(19531,2,23986),(19717,3,42975630),(19777,3,21530849),(19841,3,42298737)]
def c152: R31s:=[(19963,2,14309),(20089,3,38174925),(20149,3,18570185),(20399,2,35688)]
def c156: R31s:=[(20521,3,7885229),(20707,3,7377601),(20771,29,250235099708950758539986),(21017,11,45531662177619497)]
def c160: R31s:=[(21019,3,21476668),(21143,3,40593637),(21391,3,10323826),(21577,3,28452786)]
def c164: R31s:=[(21701,3,19449327),(22073,2,10674),(22133,2,4707),(22259,3,15441222)]
def c168: R31s:=[(22381,3,26365999),(22567,3,7161952),(22691,7,2360002531),(22817,3,40708052)]
def c172: R31s:=[(22877,10,9898876544221000),(23003,3,18347109),(23063,4,2578097892),(23189,4,2510641486)]
def c176: R31s:=[(23251,13,665389266228835421),(23311,5,307636873),(23497,3,16801909),(23561,8,88373124023)]
def c180: R31s:=[(23623,15,2363899035155624),(23747,3,36127430),(23869,255,29784074625972515542636283933108609),(23993,3,19926086)]
def c184: R31s:=[(24179,3,23714018),(24181,3,23117678),(24551,4,2863305403),(24677,3,42861882)]
def c188: R31s:=[(24799,2,54971),(24923,3,27880714),(25111,3,25614995),(25171,2,29591)]
def c192: R31s:=[(25357,4,446000811),(25667,3,27790096),(25793,3,20733330),(26041,3,22941274)]
def c196: R31s:=[(26227,3,16477598),(26597,4,22561895),(26723,2,6671),(26783,3,23113336)]
def c200: R31s:=[(27031,4,3579391321),(27281,3,6661876),(27527,3,6583966),(27529,3,20466961)]
def c204: R31s:=[(27653,16,77182862730587903),(27901,4,3917105130),(27961,3,26126969),(28087,3,16681460)]
def c208: R31s:=[(28211,3,19748916),(28643,3,36288608),(29017,3,21053145),(29077,3,19191254)]
def c212: R31s:=[(29201,3,7232764),(29327,3,8827837),(29387,3,13551916),(29389,3,16730663)]
def c216: R31s:=[(29573,2,14037),(29759,14,65753101459401),(29761,4,2846539428),(29947,4,359246335)]
def c220: R31s:=[(30071,2,2217),(30133,3,22824628),(30319,3,28137569),(30689,3,35688379)]
def c224: R31s:=[(30937,3,34277969),(31063,6,80988685439),(31123,2,19363),(31247,2,21919)]
def c228: R31s:=[(31249,3,26727289),(31991,5,144897051405),(32117,4,3260716678),(32303,3,21529445)]
def c232: R31s:=[(32363,4,1249468763),(32611,5,12777499),(32797,3,5578077),(32983,3,21542638)]
def c236: R31s:=[(33107,3,36055993),(33479,15,31427081273338649),(33791,3,21610832),(33851,3,534452)]
def c240: R31s:=[(34039,3,23083996),(34471,6,2807539272649),(34721,3,7113298),(34781,6,16108581455)]
def c244: R31s:=[(34843,3,2410897),(35153,3,448588),(35279,3,7201435),(35339,4,2844962453)]
def c248: R31s:=[(35401,4,3844793391),(35527,4,359246762),(35837,3,11982232),(35897,6,2820309673032)]
def c252: R31s:=[(35899,3,28058362),(36083,29,249927268226327751592847),(36209,4,2573806107),(36269,3,22320271)]
def c256: R31s:=[(36457,2,18999),(36643,3,31332847),(36767,3,36164609),(37013,4,2585106276)]
def c260: R31s:=[(37139,3,29433632),(37199,4,2842602148),(37201,3,12745313),(37447,3,8157846)]
def c264: R31s:=[(37511,2,20557),(37571,2,17258),(37573,4,184112489),(37633,60,16213084421048836931872799)]
def c268: R31s:=[(38069,3,13611792),(38317,3,38199572),(38377,3,26291111),(38501,3,21532077)]
def c272: R31s:=[(38749,22,3004815793073723846756),(38873,3,7187379),(39371,3,27907204),(39619,4,1726261925)]
def c276: R31s:=[(39679,4,3956688129),(39929,3,30373903),(39989,3,31030464),(40177,2,4587)]
def c280: R31s:=[(40237,3,28159809),(40361,3,26320967),(40423,3,19759176),(40487,4,1788455467)]
def c284: R31s:=[(40609,3,28132744),(41231,2,15419),(41479,3,14664809),(41539,2,11191)]
def c288: R31s:=[(41603,3,21550368),(41849,8,276997144650305),(41851,3,40694710),(41911,3,23138077)]
def c292: R31s:=[(42221,3,16977532),(42223,4,2639575446),(42283,4,3063585321),(42407,3,2742592)]
def c296: R31s:=[(42409,4,4205412353),(42533,3,40735463),(42719,3,30535903),(42841,3,20884657)]
def c300: R31s:=[(42967,3,22135719),(43151,2,28585),(43399,2,27771),(43649,3,2936766)]
def c304: R31s:=[(43711,4,2875898588),(44021,3,24535101),(44207,3,43019544),(44267,3,15611106)]
def c308: R31s:=[(44269,4,1436337305),(44453,4,1519798166),(44579,12,1410438667026094),(44641,2,18517)]
def c312: R31s:=[(44701,4,3014307495),(44887,3,31254620),(45013,7,32439316203070),(45137,3,21348343)]
def c316: R31s:=[(45197,3,42429255),(45259,3,21543746),(45569,8,276446164324928),(45631,3,26837443)]
def c320: R31s:=[(45757,4,4293543248),(45817,4,1772730984),(45943,3,7181098),(46439,37,9283257588607543357167)]
def c324: R31s:=[(46499,3,20374834),(46687,4,162424404),(46747,6,2188961901901),(46811,10,1123456799999)]
def c328: R31s:=[(46933,30,429955321078794675204930),(46997,3,40652698),(47057,6,2612810914),(47059,2,18101)]
def c332: R31s:=[(47119,3,16504197),(47431,3,26249727),(47491,14,2177036864615155760),(47741,4,2607310806)]
def c336: R31s:=[(48049,3,21702758),(48299,3,35936449),(48731,3,42844474),(48733,2,1521)]
def c340: R31s:=[(48857,3,1305912),(49043,3,17263246),(49103,2,5730),(49477,3,37296598)]
def c344: R31s:=[(49537,3,22059040),(49663,4,290825918),(49787,4,1768285833),(50033,3,37072939)]
def c348: R31s:=[(50159,3,20438582),(50221,4,1385649749),(50591,3,28577191),(50593,3,27555870)]
def c352: R31s:=[(50777,6,2726696236212),(50839,4,3063867308),(51151,3,29429257),(51461,3,541565)]
def c356: R31s:=[(51521,4,2854873753),(51647,3,35872950),(51769,3,20988785),(51893,4,2542414438)]
def c360: R31s:=[(52081,3,275),(52267,4,1726519659),(52391,3,7181121),(52453,3,39107893)]
def c364: R31s:=[(52639,4,2863551489),(53197,3,7903479),(53381,3,42257914),(53507,5,307656249)]
def c368: R31s:=[(53569,2,30366),(53629,3,5612203),(53693,4,2847823844),(53939,2,16478)]
def c372: R31s:=[(54001,9,322097688665),(54251,3,26333552),(54311,3,35848211),(54437,4,3198501121)]
def c376: R31s:=[(54497,3,20962812),(54499,12,10610896650035),(54559,4,2796148648),(54623,2,11961)]
def c380: R31s:=[(54869,16,18369280835531706624),(55057,190,2884089858046564602779214698480656080),(55117,10,9988776643221101),(55243,3,24705444)]
def c384: R31s:=[(55799,3,37533859),(55987,4,2862012840),(56171,3,26335024),(56359,2,10626)]
def c388: R31s:=[(56543,4,1377093729),(56731,4,2554752400),(57041,4,468004516),(57163,3,43036862)]
def c392: R31s:=[(57287,10,12234456678898),(57349,4,2590522261),(57413,73,650247264958056909738176904391),(57847,46,401513940191531793845408386)]
def c396: R31s:=[(58031,3,5579967),(58217,3,1835002),(58403,2,8552),(58901,3,31072570)]
def c400: R31s:=[(58963,96,52034344776396664988334920700000),(59023,3,27920658),(59149,5,121750878125),(59209,4,2876943000)]
def c404: R31s:=[(59273,3,21530642),(59333,15,2095797609710999),(59581,3,14556311),(59707,3,28157057)]
def c408: R31s:=[(60017,87,10769360000886822606277472411748),(60077,691,2701692820013977902454859050250599540786239049),(60139,3,10164073),(60449,5,22863866444)]
def c412: R31s:=[(60637,47,273770086989436231979783),(60761,3,20794825),(60821,4,778999513),(61007,20,655351138570637288400)]
def c416: R31s:=[(61379,2,11147),(61381,3,7428154),(61441,3,17809104),(61627,3,22313546)]
def c420: R31s:=[(61751,4,88507),(61813,3,43029225),(62311,29,250224826443995563136026),(62497,63,16528809986724799848843548)]
def c424: R31s:=[(62683,3,29180020),(62743,7,4876760311163),(62869,3,32773),(62929,3,35714968)]
def c428: R31s:=[(63179,7,32441333057427),(63241,3,5398335),(63487,3,22342773),(63611,4,1465164437)]
def c432: R31s:=[(63737,3,22253117),(63799,3,34475017),(64109,4,2935657557),(64171,23,6132058474955007142502)]
def c436: R31s:=[(64231,3,23634331),(64667,3,15077261),(64853,3,21582984),(65099,4,1553622677)]
def c440: R31s:=[(65101,3,3074481),(65287,3,20473365),(65657,4,3999880514),(65719,3,21456682)]
def c444: R31s:=[(65843,4,2825296231),(66029,4,18202623),(66403,4,22396671),(66463,3,554648)]
def c448: R31s:=[(66587,3,34015464),(66713,2,18718),(66959,3,17285706),(67021,3,42319458)]
def c452: R31s:=[(67271,4,2913638808),(67579,2,18344),(67829,3,11959585),(67891,2,54687)]
def c456: R31s:=[(68261,3,19919692),(68447,4,3937315564),(68449,3,62251),(68633,3,7793635)]
def c460: R31s:=[(68819,3,30852739),(68821,4,2578167704),(68881,3,5776771),(69067,4,1689556550)]
def c464: R31s:=[(69191,3,9360076),(69193,3,21562950),(69317,3,25771609),(69379,4,1716902038)]
def c468: R31s:=[(69439,3,16864861),(69997,4,2794630757),(70061,3,4790704),(70121,3,26490985)]
def c472: R31s:=[(70123,7,28370018116790),(70183,7,28383858580441),(70309,3,21427106),(70619,3,41008829)]
def c476: R31s:=[(70867,3,36483385),(70991,3,4964517),(71237,4,3853076138),(71363,4,1235898775)]
def c480: R31s:=[(71549,3,28518106),(71671,3,2566336),(71983,3,7999034),(72043,3,2214254)]
def c484: R31s:=[(72167,3,20994070),(72169,3,21365706),(72229,3,26568282),(72353,3,5399786)]
def c488: R31s:=[(72727,23,6120465638712035875524),(72911,3,28707561),(72973,3,22109476),(73037,9,25740799091657)]
def c492: R31s:=[(73471,3,35919014),(74027,3,21719705),(74587,6,2807964215538),(74771,32,1258064071569970232319)]
def c496: R31s:=[(74897,3,28395032),(74959,3,23647944),(75083,4,2505680275),(75269,3,21129752)]
def c500: R31s:=[(75329,3,39067963),(75391,47,566446935415380214586971127),(75577,3,43045252),(75641,3,20814522)]
def c504: R31s:=[(75703,3,7259758),(76259,3,16150519),(76261,3,42808242),(76507,18,1365202704355217)]
def c508: R31s:=[(76631,3,2220573),(76757,7,113409028137),(76819,3,14948641),(76943,2,10199)]
def c512: R31s:=[(77003,3,22120403),(77191,4,1503031960),(77377,61,36741150247954770909324720760),(77563,3,37732278)]
def c516: R31s:=[(77687,3,26157694),(77747,3,16537716),(77933,6,2334866785896),(78059,3,24593342)]
def c520: R31s:=[(78121,3,22226468),(78307,2,24259),(78367,82,4177230150341671243215180375314),(78553,3,2400465)]
def c524: R31s:=[(78803,110,116382946786836245625962649389),(78989,3,37465169),(79111,7,5441980811216),(79423,10,11224455577889)]
def c528: R31s:=[(79609,5,83385381593),(79669,3,26786822),(79979,3,21525588),(80167,40,1411911375690733820759)]
def c532: R31s:=[(80537,4,1074877867),(80599,3,24514925),(80849,3,6753811),(80909,3,23235805)]
def c536: R31s:=[(80911,4,1649793378),(81097,3,7702897),(81157,19,49191948808737448),(81281,3,7086950)]
def c540: R31s:=[(81283,3,185278),(81343,118,208207896944164714822230484853),(81839,4,1436386710),(81901,3,2369091)]
def w0:=c0++c4
def w1:=c8++c12
def w2:=c16++c20
def w3:=c24++c28
def w4:=c32++c36
def w5:=c40++c44
def w6:=c48++c52
def w7:=c56++c60
def w8:=c64++c68
def w9:=c72++c76
def w10:=c80++c84
def w11:=c88++c92
def w12:=c96++c100
def w13:=c104++c108
def w14:=c112++c116
def w15:=c120++c124
def w16:=c128++c132
def w17:=c136++c140
def w18:=c144++c148
def w19:=c152++c156
def w20:=c160++c164
def w21:=c168++c172
def w22:=c176++c180
def w23:=c184++c188
def w24:=c192++c196
def w25:=c200++c204
def w26:=c208++c212
def w27:=c216++c220
def w28:=c224++c228
def w29:=c232++c236
def w30:=c240++c244
def w31:=c248++c252
def w32:=c256++c260
def w33:=c264++c268
def w34:=c272++c276
def w35:=c280++c284
def w36:=c288++c292
def w37:=c296++c300
def w38:=c304++c308
def w39:=c312++c316
def w40:=c320++c324
def w41:=c328++c332
def w42:=c336++c340
def w43:=c344++c348
def w44:=c352++c356
def w45:=c360++c364
def w46:=c368++c372
def w47:=c376++c380
def w48:=c384++c388
def w49:=c392++c396
def w50:=c400++c404
def w51:=c408++c412
def w52:=c416++c420
def w53:=c424++c428
def w54:=c432++c436
def w55:=c440++c444
def w56:=c448++c452
def w57:=c456++c460
def w58:=c464++c468
def w59:=c472++c476
def w60:=c480++c484
def w61:=c488++c492
def w62:=c496++c500
def w63:=c504++c508
def w64:=c512++c516
def w65:=c520++c524
def w66:=c528++c532
def w67:=c536++c540
def w68:=w0++w1
def w69:=w2++w3
def w70:=w4++w5
def w71:=w6++w7
def w72:=w8++w9
def w73:=w10++w11
def w74:=w12++w13
def w75:=w14++w15
def w76:=w16++w17
def w77:=w18++w19
def w78:=w20++w21
def w79:=w22++w23
def w80:=w24++w25
def w81:=w26++w27
def w82:=w28++w29
def w83:=w30++w31
def w84:=w32++w33
def w85:=w34++w35
def w86:=w36++w37
def w87:=w38++w39
def w88:=w40++w41
def w89:=w42++w43
def w90:=w44++w45
def w91:=w46++w47
def w92:=w48++w49
def w93:=w50++w51
def w94:=w52++w53
def w95:=w54++w55
def w96:=w56++w57
def w97:=w58++w59
def w98:=w60++w61
def w99:=w62++w63
def w100:=w64++w65
def w101:=w66++w67
def w102:=w68++w69
def w103:=w70++w71
def w104:=w72++w73
def w105:=w74++w75
def w106:=w76++w77
def w107:=w78++w79
def w108:=w80++w81
def w109:=w82++w83
def w110:=w84++w85
def w111:=w86++w87
def w112:=w88++w89
def w113:=w90++w91
def w114:=w92++w93
def w115:=w94++w95
def w116:=w96++w97
def w117:=w98++w99
def w118:=w100++w101
def w119:=w102++w103
def w120:=w104++w105
def w121:=w106++w107
def w122:=w108++w109
def w123:=w110++w111
def w124:=w112++w113
def w125:=w114++w115
def w126:=w116++w117
def w127:=w119++w120
def w128:=w121++w122
def w129:=w123++w124
def w130:=w125++w126
def w131:=w127++w128
def w132:=w129++w130
def w133:=w131++w132
def w134:=w133++w118
def rows31:=w134
end SReg.Cert.OneTable
end
section
namespace SReg.Cert.OneTable
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def valid (p: ℕ) (r: ℕ × ℕ × ℕ):=good p r.1 (unpack p r)
lemma J {f : Row → Bool} {a b : List Row} (x : a.all f = true) (y : b.all f = true) : (a++b).all f = true:=by simp only [List.all_append,x,y,Bool.and_self]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem all17: rows17.all (valid 17):= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem all19: rows19.all (valid 19):= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem all23: rows23.all (valid 23):= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def okg0:=show g0.all (valid 29) from by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def okg4:=show g4.all (valid 29) from by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def okg8:=show g8.all (valid 29) from by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def okg12:=show g12.all (valid 29) from by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def okg16:=show g16.all (valid 29) from by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def okg20:=show g20.all (valid 29) from by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def okg24:=show g24.all (valid 29) from by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def okg28:=show g28.all (valid 29) from by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def okg32:=show g32.all (valid 29) from by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def okg36:=show g36.all (valid 29) from by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def okg40:=show g40.all (valid 29) from by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def okg44:=show g44.all (valid 29) from by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def okg48:=show g48.all (valid 29) from by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def okg52:=show g52.all (valid 29) from by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def okg56:=show g56.all (valid 29) from by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def okg60:=show g60.all (valid 29) from by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def okg64:=show g64.all (valid 29) from by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def okg68:=show g68.all (valid 29) from by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def okg72:=show g72.all (valid 29) from by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def okg76:=show g76.all (valid 29) from by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def okg80:=show g80.all (valid 29) from by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def okg84:=show g84.all (valid 29) from by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def okg88:=show g88.all (valid 29) from by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def okg92:=show g92.all (valid 29) from by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def okg96:=show g96.all (valid 29) from by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def okg100:=show g100.all (valid 29) from by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def okg104:=show g104.all (valid 29) from by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def okg108:=show g108.all (valid 29) from by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def okg112:=show g112.all (valid 29) from by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def okg116:=show g116.all (valid 29) from by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def okg120:=show g120.all (valid 29) from by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def okg124:=show g124.all (valid 29) from by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def okg128:=show g128.all (valid 29) from by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def okg132:=show g132.all (valid 29) from by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def okg136:=show g136.all (valid 29) from by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def okg140:=show g140.all (valid 29) from by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def okg144:=show g144.all (valid 29) from by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def okg148:=show g148.all (valid 29) from by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def okg152:=show g152.all (valid 29) from by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def okg156:=show g156.all (valid 29) from by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def okg160:=show g160.all (valid 29) from by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def okg164:=show g164.all (valid 29) from by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def okg168:=show g168.all (valid 29) from by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def okg172:=show g172.all (valid 29) from by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def okg176:=show g176.all (valid 29) from by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def okg180:=show g180.all (valid 29) from by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def okg184:=show g184.all (valid 29) from by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def okg188:=show g188.all (valid 29) from by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def okg192:=show g192.all (valid 29) from by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def okg196:=show g196.all (valid 29) from by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def okg200:=show g200.all (valid 29) from by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def okg204:=show g204.all (valid 29) from by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def okg208:=show g208.all (valid 29) from by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def Hu0:=@J (valid 29) g0 g4 okg0 okg4
def Hu1:=@J (valid 29) g8 g12 okg8 okg12
def Hu2:=@J (valid 29) g16 g20 okg16 okg20
def Hu3:=@J (valid 29) g24 g28 okg24 okg28
def Hu4:=@J (valid 29) g32 g36 okg32 okg36
def Hu5:=@J (valid 29) g40 g44 okg40 okg44
def Hu6:=@J (valid 29) g48 g52 okg48 okg52
def Hu7:=@J (valid 29) g56 g60 okg56 okg60
def Hu8:=@J (valid 29) g64 g68 okg64 okg68
def Hu9:=@J (valid 29) g72 g76 okg72 okg76
def Hu10:=@J (valid 29) g80 g84 okg80 okg84
def Hu11:=@J (valid 29) g88 g92 okg88 okg92
def Hu12:=@J (valid 29) g96 g100 okg96 okg100
def Hu13:=@J (valid 29) g104 g108 okg104 okg108
def Hu14:=@J (valid 29) g112 g116 okg112 okg116
def Hu15:=@J (valid 29) g120 g124 okg120 okg124
def Hu16:=@J (valid 29) g128 g132 okg128 okg132
def Hu17:=@J (valid 29) g136 g140 okg136 okg140
def Hu18:=@J (valid 29) g144 g148 okg144 okg148
def Hu19:=@J (valid 29) g152 g156 okg152 okg156
def Hu20:=@J (valid 29) g160 g164 okg160 okg164
def Hu21:=@J (valid 29) g168 g172 okg168 okg172
def Hu22:=@J (valid 29) g176 g180 okg176 okg180
def Hu23:=@J (valid 29) g184 g188 okg184 okg188
def Hu24:=@J (valid 29) g192 g196 okg192 okg196
def Hu25:=@J (valid 29) g200 g204 okg200 okg204
def Hu26:=@J (valid 29) u0 u1 Hu0 Hu1
def Hu27:=@J (valid 29) u2 u3 Hu2 Hu3
def Hu28:=@J (valid 29) u4 u5 Hu4 Hu5
def Hu29:=@J (valid 29) u6 u7 Hu6 Hu7
def Hu30:=@J (valid 29) u8 u9 Hu8 Hu9
def Hu31:=@J (valid 29) u10 u11 Hu10 Hu11
def Hu32:=@J (valid 29) u12 u13 Hu12 Hu13
def Hu33:=@J (valid 29) u14 u15 Hu14 Hu15
def Hu34:=@J (valid 29) u16 u17 Hu16 Hu17
def Hu35:=@J (valid 29) u18 u19 Hu18 Hu19
def Hu36:=@J (valid 29) u20 u21 Hu20 Hu21
def Hu37:=@J (valid 29) u22 u23 Hu22 Hu23
def Hu38:=@J (valid 29) u24 u25 Hu24 Hu25
def Hu39:=@J (valid 29) u26 u27 Hu26 Hu27
def Hu40:=@J (valid 29) u28 u29 Hu28 Hu29
def Hu41:=@J (valid 29) u30 u31 Hu30 Hu31
def Hu42:=@J (valid 29) u32 u33 Hu32 Hu33
def Hu43:=@J (valid 29) u34 u35 Hu34 Hu35
def Hu44:=@J (valid 29) u36 u37 Hu36 Hu37
def Hu45:=@J (valid 29) u38 g208 Hu38 okg208
def Hu46:=@J (valid 29) u39 u40 Hu39 Hu40
def Hu47:=@J (valid 29) u41 u42 Hu41 Hu42
def Hu48:=@J (valid 29) u43 u44 Hu43 Hu44
def Hu49:=@J (valid 29) u46 u47 Hu46 Hu47
def Hu50:=@J (valid 29) u48 u45 Hu48 Hu45
def Hu51:=@J (valid 29) u49 u50 Hu49 Hu50
theorem all29: rows29.all (valid 29):=Hu51
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def h0:=show c0.all (valid 31) from by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def h4:=show c4.all (valid 31) from by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def h8:=show c8.all (valid 31) from by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def h12:=show c12.all (valid 31) from by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def h16:=show c16.all (valid 31) from by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def h20:=show c20.all (valid 31) from by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def h24:=show c24.all (valid 31) from by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def h28:=show c28.all (valid 31) from by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def h32:=show c32.all (valid 31) from by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def h36:=show c36.all (valid 31) from by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def h40:=show c40.all (valid 31) from by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def h44:=show c44.all (valid 31) from by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def h48:=show c48.all (valid 31) from by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def h52:=show c52.all (valid 31) from by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def h56:=show c56.all (valid 31) from by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def h60:=show c60.all (valid 31) from by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def h64:=show c64.all (valid 31) from by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def h68:=show c68.all (valid 31) from by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def h72:=show c72.all (valid 31) from by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def h76:=show c76.all (valid 31) from by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def h80:=show c80.all (valid 31) from by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def h84:=show c84.all (valid 31) from by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def h88:=show c88.all (valid 31) from by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def h92:=show c92.all (valid 31) from by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def h96:=show c96.all (valid 31) from by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def h100:=show c100.all (valid 31) from by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def h104:=show c104.all (valid 31) from by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def h108:=show c108.all (valid 31) from by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def h112:=show c112.all (valid 31) from by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def h116:=show c116.all (valid 31) from by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def h120:=show c120.all (valid 31) from by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def h124:=show c124.all (valid 31) from by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def h128:=show c128.all (valid 31) from by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def h132:=show c132.all (valid 31) from by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def h136:=show c136.all (valid 31) from by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def h140:=show c140.all (valid 31) from by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def h144:=show c144.all (valid 31) from by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def h148:=show c148.all (valid 31) from by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def h152:=show c152.all (valid 31) from by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def h156:=show c156.all (valid 31) from by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def h160:=show c160.all (valid 31) from by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def h164:=show c164.all (valid 31) from by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def h168:=show c168.all (valid 31) from by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def h172:=show c172.all (valid 31) from by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def h176:=show c176.all (valid 31) from by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def h180:=show c180.all (valid 31) from by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def h184:=show c184.all (valid 31) from by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def h188:=show c188.all (valid 31) from by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def h192:=show c192.all (valid 31) from by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def h196:=show c196.all (valid 31) from by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def h200:=show c200.all (valid 31) from by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def h204:=show c204.all (valid 31) from by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def h208:=show c208.all (valid 31) from by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def h212:=show c212.all (valid 31) from by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def h216:=show c216.all (valid 31) from by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def h220:=show c220.all (valid 31) from by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def h224:=show c224.all (valid 31) from by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def h228:=show c228.all (valid 31) from by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def h232:=show c232.all (valid 31) from by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def h236:=show c236.all (valid 31) from by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def h240:=show c240.all (valid 31) from by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def h244:=show c244.all (valid 31) from by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def h248:=show c248.all (valid 31) from by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def h252:=show c252.all (valid 31) from by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def h256:=show c256.all (valid 31) from by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def h260:=show c260.all (valid 31) from by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def h264:=show c264.all (valid 31) from by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def h268:=show c268.all (valid 31) from by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def h272:=show c272.all (valid 31) from by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def h276:=show c276.all (valid 31) from by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def h280:=show c280.all (valid 31) from by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def h284:=show c284.all (valid 31) from by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def h288:=show c288.all (valid 31) from by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def h292:=show c292.all (valid 31) from by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def h296:=show c296.all (valid 31) from by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def h300:=show c300.all (valid 31) from by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def h304:=show c304.all (valid 31) from by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def h308:=show c308.all (valid 31) from by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def h312:=show c312.all (valid 31) from by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def h316:=show c316.all (valid 31) from by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def h320:=show c320.all (valid 31) from by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def h324:=show c324.all (valid 31) from by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def h328:=show c328.all (valid 31) from by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def h332:=show c332.all (valid 31) from by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def h336:=show c336.all (valid 31) from by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def h340:=show c340.all (valid 31) from by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def h344:=show c344.all (valid 31) from by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def h348:=show c348.all (valid 31) from by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def h352:=show c352.all (valid 31) from by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def h356:=show c356.all (valid 31) from by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def h360:=show c360.all (valid 31) from by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def h364:=show c364.all (valid 31) from by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def h368:=show c368.all (valid 31) from by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def h372:=show c372.all (valid 31) from by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def h376:=show c376.all (valid 31) from by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def h380:=show c380.all (valid 31) from by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def h384:=show c384.all (valid 31) from by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def h388:=show c388.all (valid 31) from by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def h392:=show c392.all (valid 31) from by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def h396:=show c396.all (valid 31) from by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def h400:=show c400.all (valid 31) from by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def h404:=show c404.all (valid 31) from by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def h408:=show c408.all (valid 31) from by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def h412:=show c412.all (valid 31) from by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def h416:=show c416.all (valid 31) from by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def h420:=show c420.all (valid 31) from by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def h424:=show c424.all (valid 31) from by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def h428:=show c428.all (valid 31) from by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def h432:=show c432.all (valid 31) from by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def h436:=show c436.all (valid 31) from by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def h440:=show c440.all (valid 31) from by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def h444:=show c444.all (valid 31) from by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def h448:=show c448.all (valid 31) from by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def h452:=show c452.all (valid 31) from by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def h456:=show c456.all (valid 31) from by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def h460:=show c460.all (valid 31) from by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def h464:=show c464.all (valid 31) from by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def h468:=show c468.all (valid 31) from by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def h472:=show c472.all (valid 31) from by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def h476:=show c476.all (valid 31) from by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def h480:=show c480.all (valid 31) from by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def h484:=show c484.all (valid 31) from by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def h488:=show c488.all (valid 31) from by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def h492:=show c492.all (valid 31) from by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def h496:=show c496.all (valid 31) from by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def h500:=show c500.all (valid 31) from by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def h504:=show c504.all (valid 31) from by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def h508:=show c508.all (valid 31) from by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def h512:=show c512.all (valid 31) from by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def h516:=show c516.all (valid 31) from by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def h520:=show c520.all (valid 31) from by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def h524:=show c524.all (valid 31) from by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def h528:=show c528.all (valid 31) from by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def h532:=show c532.all (valid 31) from by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def h536:=show c536.all (valid 31) from by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def h540:=show c540.all (valid 31) from by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def Hw0:=@J (valid 31) c0 c4 h0 h4
def Hw1:=@J (valid 31) c8 c12 h8 h12
def Hw2:=@J (valid 31) c16 c20 h16 h20
def Hw3:=@J (valid 31) c24 c28 h24 h28
def Hw4:=@J (valid 31) c32 c36 h32 h36
def Hw5:=@J (valid 31) c40 c44 h40 h44
def Hw6:=@J (valid 31) c48 c52 h48 h52
def Hw7:=@J (valid 31) c56 c60 h56 h60
def Hw8:=@J (valid 31) c64 c68 h64 h68
def Hw9:=@J (valid 31) c72 c76 h72 h76
def Hw10:=@J (valid 31) c80 c84 h80 h84
def Hw11:=@J (valid 31) c88 c92 h88 h92
def Hw12:=@J (valid 31) c96 c100 h96 h100
def Hw13:=@J (valid 31) c104 c108 h104 h108
def Hw14:=@J (valid 31) c112 c116 h112 h116
def Hw15:=@J (valid 31) c120 c124 h120 h124
def Hw16:=@J (valid 31) c128 c132 h128 h132
def Hw17:=@J (valid 31) c136 c140 h136 h140
def Hw18:=@J (valid 31) c144 c148 h144 h148
def Hw19:=@J (valid 31) c152 c156 h152 h156
def Hw20:=@J (valid 31) c160 c164 h160 h164
def Hw21:=@J (valid 31) c168 c172 h168 h172
def Hw22:=@J (valid 31) c176 c180 h176 h180
def Hw23:=@J (valid 31) c184 c188 h184 h188
def Hw24:=@J (valid 31) c192 c196 h192 h196
def Hw25:=@J (valid 31) c200 c204 h200 h204
def Hw26:=@J (valid 31) c208 c212 h208 h212
def Hw27:=@J (valid 31) c216 c220 h216 h220
def Hw28:=@J (valid 31) c224 c228 h224 h228
def Hw29:=@J (valid 31) c232 c236 h232 h236
def Hw30:=@J (valid 31) c240 c244 h240 h244
def Hw31:=@J (valid 31) c248 c252 h248 h252
def Hw32:=@J (valid 31) c256 c260 h256 h260
def Hw33:=@J (valid 31) c264 c268 h264 h268
def Hw34:=@J (valid 31) c272 c276 h272 h276
def Hw35:=@J (valid 31) c280 c284 h280 h284
def Hw36:=@J (valid 31) c288 c292 h288 h292
def Hw37:=@J (valid 31) c296 c300 h296 h300
def Hw38:=@J (valid 31) c304 c308 h304 h308
def Hw39:=@J (valid 31) c312 c316 h312 h316
def Hw40:=@J (valid 31) c320 c324 h320 h324
def Hw41:=@J (valid 31) c328 c332 h328 h332
def Hw42:=@J (valid 31) c336 c340 h336 h340
def Hw43:=@J (valid 31) c344 c348 h344 h348
def Hw44:=@J (valid 31) c352 c356 h352 h356
def Hw45:=@J (valid 31) c360 c364 h360 h364
def Hw46:=@J (valid 31) c368 c372 h368 h372
def Hw47:=@J (valid 31) c376 c380 h376 h380
def Hw48:=@J (valid 31) c384 c388 h384 h388
def Hw49:=@J (valid 31) c392 c396 h392 h396
def Hw50:=@J (valid 31) c400 c404 h400 h404
def Hw51:=@J (valid 31) c408 c412 h408 h412
def Hw52:=@J (valid 31) c416 c420 h416 h420
def Hw53:=@J (valid 31) c424 c428 h424 h428
def Hw54:=@J (valid 31) c432 c436 h432 h436
def Hw55:=@J (valid 31) c440 c444 h440 h444
def Hw56:=@J (valid 31) c448 c452 h448 h452
def Hw57:=@J (valid 31) c456 c460 h456 h460
def Hw58:=@J (valid 31) c464 c468 h464 h468
def Hw59:=@J (valid 31) c472 c476 h472 h476
def Hw60:=@J (valid 31) c480 c484 h480 h484
def Hw61:=@J (valid 31) c488 c492 h488 h492
def Hw62:=@J (valid 31) c496 c500 h496 h500
def Hw63:=@J (valid 31) c504 c508 h504 h508
def Hw64:=@J (valid 31) c512 c516 h512 h516
def Hw65:=@J (valid 31) c520 c524 h520 h524
def Hw66:=@J (valid 31) c528 c532 h528 h532
def Hw67:=@J (valid 31) c536 c540 h536 h540
def Hw68:=@J (valid 31) w0 w1 Hw0 Hw1
def Hw69:=@J (valid 31) w2 w3 Hw2 Hw3
def Hw70:=@J (valid 31) w4 w5 Hw4 Hw5
def Hw71:=@J (valid 31) w6 w7 Hw6 Hw7
def Hw72:=@J (valid 31) w8 w9 Hw8 Hw9
def Hw73:=@J (valid 31) w10 w11 Hw10 Hw11
def Hw74:=@J (valid 31) w12 w13 Hw12 Hw13
def Hw75:=@J (valid 31) w14 w15 Hw14 Hw15
def Hw76:=@J (valid 31) w16 w17 Hw16 Hw17
def Hw77:=@J (valid 31) w18 w19 Hw18 Hw19
def Hw78:=@J (valid 31) w20 w21 Hw20 Hw21
def Hw79:=@J (valid 31) w22 w23 Hw22 Hw23
def Hw80:=@J (valid 31) w24 w25 Hw24 Hw25
def Hw81:=@J (valid 31) w26 w27 Hw26 Hw27
def Hw82:=@J (valid 31) w28 w29 Hw28 Hw29
def Hw83:=@J (valid 31) w30 w31 Hw30 Hw31
def Hw84:=@J (valid 31) w32 w33 Hw32 Hw33
def Hw85:=@J (valid 31) w34 w35 Hw34 Hw35
def Hw86:=@J (valid 31) w36 w37 Hw36 Hw37
def Hw87:=@J (valid 31) w38 w39 Hw38 Hw39
def Hw88:=@J (valid 31) w40 w41 Hw40 Hw41
def Hw89:=@J (valid 31) w42 w43 Hw42 Hw43
def Hw90:=@J (valid 31) w44 w45 Hw44 Hw45
def Hw91:=@J (valid 31) w46 w47 Hw46 Hw47
def Hw92:=@J (valid 31) w48 w49 Hw48 Hw49
def Hw93:=@J (valid 31) w50 w51 Hw50 Hw51
def Hw94:=@J (valid 31) w52 w53 Hw52 Hw53
def Hw95:=@J (valid 31) w54 w55 Hw54 Hw55
def Hw96:=@J (valid 31) w56 w57 Hw56 Hw57
def Hw97:=@J (valid 31) w58 w59 Hw58 Hw59
def Hw98:=@J (valid 31) w60 w61 Hw60 Hw61
def Hw99:=@J (valid 31) w62 w63 Hw62 Hw63
def Hw100:=@J (valid 31) w64 w65 Hw64 Hw65
def Hw101:=@J (valid 31) w66 w67 Hw66 Hw67
def Hw102:=@J (valid 31) w68 w69 Hw68 Hw69
def Hw103:=@J (valid 31) w70 w71 Hw70 Hw71
def Hw104:=@J (valid 31) w72 w73 Hw72 Hw73
def Hw105:=@J (valid 31) w74 w75 Hw74 Hw75
def Hw106:=@J (valid 31) w76 w77 Hw76 Hw77
def Hw107:=@J (valid 31) w78 w79 Hw78 Hw79
def Hw108:=@J (valid 31) w80 w81 Hw80 Hw81
def Hw109:=@J (valid 31) w82 w83 Hw82 Hw83
def Hw110:=@J (valid 31) w84 w85 Hw84 Hw85
def Hw111:=@J (valid 31) w86 w87 Hw86 Hw87
def Hw112:=@J (valid 31) w88 w89 Hw88 Hw89
def Hw113:=@J (valid 31) w90 w91 Hw90 Hw91
def Hw114:=@J (valid 31) w92 w93 Hw92 Hw93
def Hw115:=@J (valid 31) w94 w95 Hw94 Hw95
def Hw116:=@J (valid 31) w96 w97 Hw96 Hw97
def Hw117:=@J (valid 31) w98 w99 Hw98 Hw99
def Hw118:=@J (valid 31) w100 w101 Hw100 Hw101
def Hw119:=@J (valid 31) w102 w103 Hw102 Hw103
def Hw120:=@J (valid 31) w104 w105 Hw104 Hw105
def Hw121:=@J (valid 31) w106 w107 Hw106 Hw107
def Hw122:=@J (valid 31) w108 w109 Hw108 Hw109
def Hw123:=@J (valid 31) w110 w111 Hw110 Hw111
def Hw124:=@J (valid 31) w112 w113 Hw112 Hw113
def Hw125:=@J (valid 31) w114 w115 Hw114 Hw115
def Hw126:=@J (valid 31) w116 w117 Hw116 Hw117
def Hw127:=@J (valid 31) w119 w120 Hw119 Hw120
def Hw128:=@J (valid 31) w121 w122 Hw121 Hw122
def Hw129:=@J (valid 31) w123 w124 Hw123 Hw124
def Hw130:=@J (valid 31) w125 w126 Hw125 Hw126
def Hw131:=@J (valid 31) w127 w128 Hw127 Hw128
def Hw132:=@J (valid 31) w129 w130 Hw129 Hw130
def Hw133:=@J (valid 31) w131 w132 Hw131 Hw132
def Hw134:=@J (valid 31) w133 w118 Hw133 Hw118
theorem all31: rows31.all (valid 31):=Hw134
end SReg.Cert.OneTable
end
section
namespace SReg.Cert.OneTable
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem cover17 (q f: ℕ) (hq: q.Prime) (hf: 0 < f) (hlt: q^f < 49) (hh: q = 17 ∨ (q: ZMod 17)^(f*2)=1) : covers rows17 q (q^f):= by
  letI: Fact (Nat.Prime 17):=⟨by decide⟩
  have hle:=Nat.le_self_pow hf.ne' q
  rcases hh with rfl | hs
  · obtain ⟨r,hr,hv⟩:=List.any_eq_true.mp (show covers rows17 17 17 by decide +kernel)
    obtain ⟨hd,hN⟩:=of_decide_eq_true hv
    exact List.any_eq_true.mpr ⟨r,hr,decide_eq_true (And.intro hd (hN.trans hle))⟩
  by_cases h1: f = 1
  · subst f; rw [pow_one] at hlt ⊢; rw [one_mul] at hs
    have C: ∀ j: Fin 3,∀ a: Fin 2,let n:=17*j.val+(if a.val=0 then 1 else 16); n.Prime → n<49 → covers rows17 n n:= by decide +kernel
    rcases sq_eq_one_iff.mp hs with h|h
    · have hh:=congrArg ZMod.val h; rw [ZMod.val_natCast] at hh; change q%17=1 at hh
      have eq: 17*(q/17)+1=q:= by omega
      exact eq ▸ C ⟨q/17,by omega⟩ 0 (eq.symm ▸ hq) (eq.symm ▸ hlt)
    · have hh:=congrArg ZMod.val h; rw [ZMod.val_natCast] at hh; change q%17=16 at hh
      have eq: 17*(q/17)+16=q:= by omega
      exact eq ▸ C ⟨q/17,by omega⟩ 1 (eq.symm ▸ hq) (eq.symm ▸ hlt)
  · have h2:=Nat.pow_le_pow_right hq.pos (show 2 ≤ f by omega)
    have ha: q < 8:= by by_contra! hh; have:=Nat.pow_le_pow_left hh 2; omega
    have hb: f < 6:= by by_contra! hh; have:=(Nat.pow_le_pow_left hq.two_le 6).trans (Nat.pow_le_pow_right hq.pos hh); omega
    have C: ∀ a: Fin 8,a.val.Prime → ∀ b: Fin 6,1 < b.val → a.val^b.val < 49 → (a.val: ZMod 17)^(b.val*2)=1 → covers rows17 a.val (a.val^b.val):= by decide +kernel
    exact C ⟨q,ha⟩ hq ⟨f,hb⟩ (by change 1 < f; omega) hlt hs
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem cover19 (q f: ℕ) (hq: q.Prime) (hf: 0 < f) (hlt: q^f < 123) (hh: q = 19 ∨ (q: ZMod 19)^(f*2)=1) : covers rows19 q (q^f):= by
  letI: Fact (Nat.Prime 19):=⟨by decide⟩
  have hle:=Nat.le_self_pow hf.ne' q
  rcases hh with rfl | hs
  · obtain ⟨r,hr,hv⟩:=List.any_eq_true.mp (show covers rows19 19 19 by decide +kernel)
    obtain ⟨hd,hN⟩:=of_decide_eq_true hv
    exact List.any_eq_true.mpr ⟨r,hr,decide_eq_true (And.intro hd (hN.trans hle))⟩
  by_cases h1: f = 1
  · subst f; rw [pow_one] at hlt ⊢; rw [one_mul] at hs
    have C: ∀ j: Fin 7,∀ a: Fin 2,let n:=19*j.val+(if a.val=0 then 1 else 18); n.Prime → n<123 → covers rows19 n n:= by decide +kernel
    rcases sq_eq_one_iff.mp hs with h|h
    · have hh:=congrArg ZMod.val h; rw [ZMod.val_natCast] at hh; change q%19=1 at hh
      have eq: 19*(q/19)+1=q:= by omega
      exact eq ▸ C ⟨q/19,by omega⟩ 0 (eq.symm ▸ hq) (eq.symm ▸ hlt)
    · have hh:=congrArg ZMod.val h; rw [ZMod.val_natCast] at hh; change q%19=18 at hh
      have eq: 19*(q/19)+18=q:= by omega
      exact eq ▸ C ⟨q/19,by omega⟩ 1 (eq.symm ▸ hq) (eq.symm ▸ hlt)
  · have h2:=Nat.pow_le_pow_right hq.pos (show 2 ≤ f by omega)
    have ha: q < 12:= by by_contra! hh; have:=Nat.pow_le_pow_left hh 2; omega
    have hb: f < 7:= by by_contra! hh; have:=(Nat.pow_le_pow_left hq.two_le 7).trans (Nat.pow_le_pow_right hq.pos hh); omega
    have C: ∀ a: Fin 12,a.val.Prime → ∀ b: Fin 7,1 < b.val → a.val^b.val < 123 → (a.val: ZMod 19)^(b.val*2)=1 → covers rows19 a.val (a.val^b.val):= by decide +kernel
    exact C ⟨q,ha⟩ hq ⟨f,hb⟩ (by change 1 < f; omega) hlt hs
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem cover23 (q f: ℕ) (hq: q.Prime) (hf: 0 < f) (hlt: q^f < 901) (hh: q = 23 ∨ (q: ZMod 23)^(f*2)=1) : covers rows23 q (q^f):= by
  letI: Fact (Nat.Prime 23):=⟨by decide⟩
  have hle:=Nat.le_self_pow hf.ne' q
  rcases hh with rfl | hs
  · obtain ⟨r,hr,hv⟩:=List.any_eq_true.mp (show covers rows23 23 23 by decide +kernel)
    obtain ⟨hd,hN⟩:=of_decide_eq_true hv
    exact List.any_eq_true.mpr ⟨r,hr,decide_eq_true (And.intro hd (hN.trans hle))⟩
  by_cases h1: f = 1
  · subst f; rw [pow_one] at hlt ⊢; rw [one_mul] at hs
    have C: ∀ j: Fin 40,∀ a: Fin 2,let n:=23*j.val+(if a.val=0 then 1 else 22); n.Prime → n<901 → covers rows23 n n:= by decide +kernel
    rcases sq_eq_one_iff.mp hs with h|h
    · have hh:=congrArg ZMod.val h; rw [ZMod.val_natCast] at hh; change q%23=1 at hh
      have eq: 23*(q/23)+1=q:= by omega
      exact eq ▸ C ⟨q/23,by omega⟩ 0 (eq.symm ▸ hq) (eq.symm ▸ hlt)
    · have hh:=congrArg ZMod.val h; rw [ZMod.val_natCast] at hh; change q%23=22 at hh
      have eq: 23*(q/23)+22=q:= by omega
      exact eq ▸ C ⟨q/23,by omega⟩ 1 (eq.symm ▸ hq) (eq.symm ▸ hlt)
  · have h2:=Nat.pow_le_pow_right hq.pos (show 2 ≤ f by omega)
    have ha: q < 31:= by by_contra! hh; have:=Nat.pow_le_pow_left hh 2; omega
    have hb: f < 10:= by by_contra! hh; have:=(Nat.pow_le_pow_left hq.two_le 10).trans (Nat.pow_le_pow_right hq.pos hh); omega
    have C: ∀ a: Fin 31,a.val.Prime → ∀ b: Fin 10,1 < b.val → a.val^b.val < 901 → (a.val: ZMod 23)^(b.val*2)=1 → covers rows23 a.val (a.val^b.val):= by decide +kernel
    exact C ⟨q,ha⟩ hq ⟨f,hb⟩ (by change 1 < f; omega) hlt hs
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def rp396 (rs: List Row) (i q n: ℕ) : Bool:=match rs[i]? with
  | some r => decide (q ∣ r.1 ∧ r.1 ≤ n)
  | none => false
lemma rp397 {rs: List Row} {i q n} (h: rp396 rs i q n) : covers rs q n:= by
  unfold rp396 at h
  split at h
  next r he => exact List.any_eq_true.mpr ⟨r,List.mem_of_getElem? he,h⟩
  next => contradiction
def sieveOK (rs: List Row) (p B n: ℕ) : List ℕ → Bool
  | [] => true
  | d :: ds => (decide (n < 2 ∨ B ≤ n) || (if d%2=0 then decide (1 < d/2 ∧ d/2 < n ∧ d/2 ∣ n) else rp396 rs (d/2) n n)) && sieveOK rs p B (n+p) ds
lemma rp398 {rs: List Row} {p B n: ℕ} {ds: List ℕ} (h: sieveOK rs p B n ds) {j: ℕ} (hj: j < ds.length) (hp: (n+p*j).Prime) (hb: n+p*j < B) : covers rs (n+p*j) (n+p*j):= by
  induction ds generalizing n j with
  | nil => simp at hj
  | cons d ds ih =>
    obtain ⟨ha,ht⟩:=Bool.and_eq_true_iff.mp h
    cases j with
    | zero =>
      simp only [Nat.mul_zero,Nat.add_zero] at hp hb ⊢
      rcases Bool.or_eq_true_iff.mp ha with he|he
      · rcases of_decide_eq_true he with h|h <;> have:=hp.two_le <;> omega
      · split at he
        next => obtain ⟨h1,h2,h3⟩:=of_decide_eq_true he; rcases (Nat.dvd_prime hp).mp h3 with h|h <;> omega
        next => exact rp397 he
    | succ j =>
      rw [Nat.mul_succ] at hp hb ⊢
      simpa only [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using ih (n:=n+p) ht (j:=j) (by simpa using hj) (by simpa only [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using hp) (by simpa only [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using hb)
def rp399: List ℕ:=[0,4,9,4,6,4,10,4,15,4,6,4,19,4,22,4,6,4,25,4,14,4,6,4,34,4,10,4,6,4,26,4,29,4,6,4,10,4,31,4,6,4,46,4,35,4,6,4,14,4,37,4,6,4,39,4,10,4,6,4,41,4,14,4,6,4,10,4,45,4,6,4,51,4,38,4,6,4,62,4,22,4,6,4,57,4,10,4,6,4,14,4,34,4,6,4,10,4,63,4,6,4,22,4,14,4,6,4,26,4,67,4,6,4,69,4,10,4,6,4,118,4,71,4,6,4,10,4,94,4,6,4,14,4,26,4,6,4,79,4,62,4,6,4,81,4,10,4,6,4,38,4,85,4,6,4,10,4,89,4,6,4,74,4,134,4,6,4,22,4,97,4,6,4,14,4,10,4,6,4,46,4,101,4,6,4,10,4,14,4,6,4,105,4,34,4,6,4,111,4,113,4,6,4,122,4,10,4,6,4,119,4,22,4,6,4,10,4,123,4,6,4,94,4,146,4,6,4,34,4,14,4,6,4,22,4,10,4,6,4,131,4,133,4,6,4,10,4,135,4,6,4,139,4,106,4,6,4,14,4,143,4,6,4,26,4,10,4,6,4,82,4,14,4,6,4,10,4,22,4,6,4,147,4,149,4,6,4,153,4,26,4,6,4,157,4,10,4,6,4,14,4,38,4,6,4,10,4,163,4,6,4,165,4,14,4,6,4,46,4,169,4,6,4,173,4,10,4,6,4,34,4,177,4,6,4,10,4,181,4,6,4,14,4,22,4,6,4,187,4,189,4,6,4,191,4,10,4,6,4,106,4,193,4,6,4,10,4,26,4,6,4,199,4,201,4,6,4,38,4,206,4,6,4]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem rp400: sieveOK rows29 29 25131 1 rp399:= by decide +kernel
set_option maxRecDepth 100000 in
theorem rp401 (j: ℕ) (lo: 0 ≤ j) (hi: j < 384) (hp: (29*j+1).Prime) (hb: 29*j+1 < 25131) : covers rows29 (29*j+1) (29*j+1):= by
  have he: 1+29*(j-0) = 29*j+1:= by omega
  exact he ▸ rp398 rp400 (j:=j-0) (by change j-0 < 384; omega) (he.symm ▸ hp) (he.symm ▸ hb)
def rp402: List ℕ:=[14,4,10,4,6,4,207,4,209,4,6,4,10,4,14,4,6,4,178,4,215,4,6,4,219,4,22,4,6,4,221,4,10,4,6,4,26,4,223,4,6,4,10,4,225,4,6,4,22,4,82,4,6,4,229,4,14,4,6,4,158,4,10,4,6,4,62,4,233,4,6,4,10,4,74,4,6,4,239,4,241,4,6,4,14,4,86,4,6,4,118,4,10,4,6,4,247,4,14,4,6,4,10,4,249,4,6,4,38,4,251,4,6,4,22,4,34,4,6,4,94,4,10,4,6,4,14,4,62,4,6,4,10,4,166,4,6,4,259,4,14,4,6,4,261,4,38,4,6,4,34,4,10,4,6,4,267,4,22,4,6,4,10,4,46,4,6,4,14,4,271,4,6,4,273,4,218,4,6,4,22,4,10,4,6,4,122,4,106,4,6,4,10,4,279,4,6,4,281,4,283,4,6,4,287,4,142,4,6,4,14,4,10,4,6,4,293,4,26,4,6,4,10,4,14,4,6,4,299,4,301,4,6,4,307,4,309,4,6,4,311,4,10,4,6,4,22,4,317,4,6,4,10,4,321,4,6,4,86,4,38,4,6,4,325,4,14,4,6,4,26,4,10,4,6,4,331,4,146,4,6,4,10,4,333,4,6,4,337,4,22,4,6,4,14,4,26,4,6,4,166,4,10,4,6,4,345,4,14,4,6,4,10,4,62,4,6,4,351,4,34,4,6,4,353,4,118,4,6,4,355,4,10,4,6,4,14,4,359,4,6,4,10,4,86,4,6,4,26,4,14,4,6,4,34,4,22,4,6,4,369,4,10,4,6,4,371,4,226,4,6,4,10,4,26,4,6,4,14,4,375,4,6,4]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem rp403: sieveOK rows29 29 25131 11137 rp402:= by decide +kernel
set_option maxRecDepth 100000 in
theorem rp404 (j: ℕ) (lo: 384 ≤ j) (hi: j < 768) (hp: (29*j+1).Prime) (hb: 29*j+1 < 25131) : covers rows29 (29*j+1) (29*j+1):= by
  have he: 11137+29*(j-384) = 29*j+1:= by omega
  exact he ▸ rp398 rp403 (j:=j-384) (by change j-384 < 384; omega) (he.symm ▸ hp) (he.symm ▸ hb)
def rp405: List ℕ:=[379,4,274,4,6,4,381,4,10,4,6,4,385,4,387,4,6,4,10,4,389,4,6,4,206,4,391,4,6,4,393,4,395,4,6,4,14,4,10,4,6,4,26,4,399,4,6,4,10,4,14,4,6,4,62,4,46,4,6,4,22,4,403,4,6,4,38,4,10,4,6,4,34,4,407,4,6,4,10,4,411,4,6,4,413,4,415,4,6,4,298,4,14,4,6,4,417,4,10]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem rp406: sieveOK rows29 29 25131 22273 rp405:= by decide +kernel
set_option maxRecDepth 100000 in
theorem rp407 (j: ℕ) (lo: 768 ≤ j) (hi: j < 867) (hp: (29*j+1).Prime) (hb: 29*j+1 < 25131) : covers rows29 (29*j+1) (29*j+1):= by
  have he: 22273+29*(j-768) = 29*j+1:= by omega
  exact he ▸ rp398 rp406 (j:=j-768) (by change j-768 < 99; omega) (he.symm ▸ hp) (he.symm ▸ hb)
theorem rp408 (j: ℕ) (lo: 0 ≤ j) (hi: j < 768) (hp: (29*j+1).Prime) (hb: 29*j+1 < 25131) : covers rows29 (29*j+1) (29*j+1):= by
  by_cases h: j < 384
  · exact rp401 j lo h hp hb
  · exact rp404 j (by omega) hi hp hb
theorem rp409 (j: ℕ) (lo: 0 ≤ j) (hi: j < 867) (hp: (29*j+1).Prime) (hb: 29*j+1 < 25131) : covers rows29 (29*j+1) (29*j+1):= by
  by_cases h: j < 768
  · exact rp408 j lo h hp hb
  · exact rp407 j (by omega) hi hp hb
def rp410: List ℕ:=[4,6,4,10,4,13,4,6,4,34,4,17,4,6,4,21,4,23,4,6,4,14,4,10,4,6,4,27,4,22,4,6,4,10,4,14,4,6,4,38,4,33,4,6,4,62,4,26,4,6,4,22,4,10,4,6,4,82,4,74,4,6,4,10,4,43,4,6,4,47,4,49,4,6,4,53,4,14,4,6,4,55,4,10,4,6,4,59,4,61,4,6,4,10,4,22,4,6,4,26,4,65,4,6,4,14,4,62,4,6,4,34,4,10,4,6,4,22,4,14,4,6,4,10,4,26,4,6,4,73,4,86,4,6,4,75,4,77,4,6,4,46,4,10,4,6,4,14,4,83,4,6,4,10,4,87,4,6,4,91,4,14,4,6,4,93,4,95,4,6,4,99,4,10,4,6,4,26,4,34,4,6,4,10,4,103,4,6,4,14,4,38,4,6,4,107,4,109,4,6,4,115,4,10,4,6,4,74,4,117,4,6,4,10,4,121,4,6,4,125,4,82,4,6,4,127,4,22,4,6,4,14,4,10,4,6,4,134,4,129,4,6,4,10,4,14,4,6,4,22,4,137,4,6,4,26,4,141,4,6,4,142,4,10,4,6,4,38,4,145,4,6,4,10,4,106,4,6,4,46,4,26,4,6,4,151,4,14,4,6,4,155,4,10,4,6,4,159,4,161,4,6,4,10,4,38,4,6,4,178,4,166,4,6,4,14,4,167,4,6,4,171,4,10,4,6,4,175,4,14,4,6,4,10,4,179,4,6,4,183,4,94,4,6,4,158,4,185,4,6,4,118,4,10,4,6,4,14,4,22,4,6,4,10,4,195,4,6,4,197,4,14,4,6,4,203,4,194,4,6,4,22,4,10]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem rp411: sieveOK rows29 29 25131 28 rp410:= by decide +kernel
set_option maxRecDepth 100000 in
theorem rp412 (j: ℕ) (lo: 0 ≤ j) (hi: j < 384) (hp: (29*j+28).Prime) (hb: 29*j+28 < 25131) : covers rows29 (29*j+28) (29*j+28):= by
  have he: 28+29*(j-0) = 29*j+28:= by omega
  exact he ▸ rp398 rp411 (j:=j-0) (by change j-0 < 384; omega) (he.symm ▸ hp) (he.symm ▸ hb)
def rp413: List ℕ:=[4,6,4,205,4,86,4,6,4,10,4,211,4,6,4,14,4,213,4,6,4,122,4,217,4,6,4,26,4,10,4,6,4,34,4,38,4,6,4,10,4,22,4,6,4,74,4,227,4,6,4,94,4,26,4,6,4,14,4,10,4,6,4,22,4,231,4,6,4,10,4,14,4,6,4,235,4,237,4,6,4,243,4,82,4,6,4,245,4,10,4,6,4,166,4,62,4,6,4,10,4,34,4,6,4,26,4,22,4,6,4,38,4,14,4,6,4,253,4,10,4,6,4,255,4,46,4,6,4,10,4,26,4,6,4,34,4,257,4,6,4,14,4,122,4,6,4,263,4,10,4,6,4,265,4,14,4,6,4,10,4,142,4,6,4,82,4,269,4,6,4,46,4,22,4,6,4,86,4,10,4,6,4,14,4,275,4,6,4,10,4,277,4,6,4,22,4,14,4,6,4,285,4,34,4,6,4,289,4,10,4,6,4,291,4,254,4,6,4,10,4,295,4,6,4,14,4,297,4,6,4,303,4,305,4,6,4,34,4,10,4,6,4,313,4,315,4,6,4,10,4,319,4,6,4,134,4,323,4,6,4,22,4,38,4,6,4,14,4,10,4,6,4,327,4,329,4,6,4,10,4,14,4,6,4,335,4,26,4,6,4,339,4,341,4,6,4,343,4,10,4,6,4,142,4,22,4,6,4,10,4,347,4,6,4,106,4,349,4,6,4,118,4,14,4,6,4,22,4,10,4,6,4,94,4,357,4,6,4,10,4,74,4,6,4,361,4,363,4,6,4,14,4,365,4,6,4,367,4,10,4,6,4,218,4,14,4,6,4,10,4,22,4,6,4,373,4,38,4,6,4,194,4,377]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem rp414: sieveOK rows29 29 25131 11164 rp413:= by decide +kernel
set_option maxRecDepth 100000 in
theorem rp415 (j: ℕ) (lo: 384 ≤ j) (hi: j < 768) (hp: (29*j+28).Prime) (hb: 29*j+28 < 25131) : covers rows29 (29*j+28) (29*j+28):= by
  have he: 11164+29*(j-384) = 29*j+28:= by omega
  exact he ▸ rp398 rp414 (j:=j-384) (by change j-384 < 384; omega) (he.symm ▸ hp) (he.symm ▸ hb)
def rp416: List ℕ:=[4,6,4,122,4,10,4,6,4,14,4,383,4,6,4,10,4,46,4,6,4,62,4,14,4,6,4,82,4,146,4,6,4,26,4,10,4,6,4,397,4,166,4,6,4,10,4,401,4,6,4,14,4,22,4,6,4,34,4,26,4,6,4,46,4,10,4,6,4,38,4,405,4,6,4,10,4,409,4,6,4,314,4,62,4,6,4,206,4,278,4,6,4,14,4,10,4,6,0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem rp417: sieveOK rows29 29 25131 22300 rp416:= by decide +kernel
set_option maxRecDepth 100000 in
theorem rp418 (j: ℕ) (lo: 768 ≤ j) (hi: j < 867) (hp: (29*j+28).Prime) (hb: 29*j+28 < 25131) : covers rows29 (29*j+28) (29*j+28):= by
  have he: 22300+29*(j-768) = 29*j+28:= by omega
  exact he ▸ rp398 rp417 (j:=j-768) (by change j-768 < 99; omega) (he.symm ▸ hp) (he.symm ▸ hb)
theorem rp419 (j: ℕ) (lo: 0 ≤ j) (hi: j < 768) (hp: (29*j+28).Prime) (hb: 29*j+28 < 25131) : covers rows29 (29*j+28) (29*j+28):= by
  by_cases h: j < 384
  · exact rp412 j lo h hp hb
  · exact rp415 j (by omega) hi hp hb
theorem rp420 (j: ℕ) (lo: 0 ≤ j) (hi: j < 867) (hp: (29*j+28).Prime) (hb: 29*j+28 < 25131) : covers rows29 (29*j+28) (29*j+28):= by
  by_cases h: j < 768
  · exact rp419 j lo h hp hb
  · exact rp418 j (by omega) hi hp hb
def rp421: List ℕ:=[0,4,6,4,10,4,22,4,6,4,11,4,13,4,6,4,14,4,26,4,6,4,21,4,10,4,6,4,22,4,14,4,6,4,10,4,29,4,6,4,34,4,33,4,6,4,35,4,39,4,6,4,43,4,10,4,6,4,14,4,45,4,6,4,10,4,46,4,6,4,26,4,14,4,6,4,49,4,82,4,6,4,53,4,10,4,6,4,55,4,59,4,6,4,10,4,26,4,6,4,14,4,65,4,6,4,38,4,34,4,6,4,46,4,10,4,6,4,71,4,122,4,6,4,10,4,75,4,6,4,58,4,81,4,6,4,85,4,22,4,6,4,14,4,10,4,6,4,26,4,93,4,6,4,10,4,14,4,6,4,22,4,97,4,6,4,99,4,101,4,6,4,103,4,10,4,6,4,107,4,109,4,6,4,10,4,146,4,6,4,86,4,115,4,6,4,118,4,14,4,6,4,119,4,10,4,6,4,123,4,34,4,6,4,10,4,74,4,6,4,38,4,127,4,6,4,14,4,129,4,6,4,133,4,10,4,6,4,94,4,14,4,6,4,10,4,58,4,6,4,46,4,26,4,6,4,141,4,38,4,6,4,145,4,10,4,6,4,14,4,22,4,6,4,10,4,86,4,6,4,151,4,14,4,6,4,157,4,159,4,6,4,22,4,10,4,6,4,161,4,142,4,6,4,10,4,106,4,6,4,14,4,34,4,6,4,194,4,169,4,6,4,134,4,10,4,6,4,171,4,26,4,6,4,10,4,22,4,6,4,166,4,46,4,6,4,34,4,179,4,6,4,14,4,10,4,6,4,22,4,185,4,6,4,10,4,14,4,6,4,187,4,38,4,6,4,191,4,195,4,6,4,26,4]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem rp422: sieveOK rows31 31 82161 1 rp421:= by decide +kernel
set_option maxRecDepth 100000 in
theorem rp423 (j: ℕ) (lo: 0 ≤ j) (hi: j < 384) (hp: (31*j+1).Prime) (hb: 31*j+1 < 82161) : covers rows31 (31*j+1) (31*j+1):= by
  have he: 1+31*(j-0) = 31*j+1:= by omega
  exact he ▸ rp398 rp422 (j:=j-0) (by change j-0 < 384; omega) (he.symm ▸ hp) (he.symm ▸ hb)
def rp424: List ℕ:=[10,4,6,4,46,4,214,4,6,4,10,4,201,4,6,4,203,4,22,4,6,4,82,4,14,4,6,4,106,4,10,4,6,4,207,4,58,4,6,4,10,4,94,4,6,4,211,4,118,4,6,4,14,4,74,4,6,4,142,4,10,4,6,4,34,4,14,4,6,4,10,4,134,4,6,4,26,4,223,4,6,4,225,4,22,4,6,4,227,4,10,4,6,4,14,4,46,4,6,4,10,4,26,4,6,4,22,4,14,4,6,4,233,4,235,4,6,4,158,4,10,4,6,4,237,4,194,4,6,4,10,4,34,4,6,4,14,4,243,4,6,4,46,4,245,4,6,4,247,4,10,4,6,4,26,4,251,4,6,4,10,4,253,4,6,4,34,4,218,4,6,4,22,4,257,4,6,4,14,4,10,4,6,4,263,4,82,4,6,4,10,4,14,4,6,4,267,4,271,4,6,4,74,4,273,4,6,4,277,4,10,4,6,4,281,4,22,4,6,4,10,4,285,4,6,4,287,4,289,4,6,4,26,4,14,4,6,4,22,4,10,4,6,4,295,4,297,4,6,4,10,4,299,4,6,4,303,4,26,4,6,4,14,4,307,4,6,4,34,4,10,4,6,4,311,4,14,4,6,4,10,4,22,4,6,4,317,4,166,4,6,4,38,4,321,4,6,4,323,4,10,4,6,4,14,4,325,4,6,4,10,4,327,4,6,4,329,4,14,4,6,4,86,4,94,4,6,4,331,4,10,4,6,4,335,4,26,4,6,4,10,4,142,4,6,4,14,4,22,4,6,4,343,4,274,4,6,4,347,4,10,4,6,4,351,4,353,4,6,4,10,4,46,4,6,4,359,4,361,4,6,4,363,4]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem rp425: sieveOK rows31 31 82161 11905 rp424:= by decide +kernel
set_option maxRecDepth 100000 in
theorem rp426 (j: ℕ) (lo: 384 ≤ j) (hi: j < 768) (hp: (31*j+1).Prime) (hb: 31*j+1 < 82161) : covers rows31 (31*j+1) (31*j+1):= by
  have he: 11905+31*(j-384) = 31*j+1:= by omega
  exact he ▸ rp398 rp425 (j:=j-384) (by change j-384 < 384; omega) (he.symm ▸ hp) (he.symm ▸ hb)
def rp427: List ℕ:=[58,4,6,4,14,4,10,4,6,4,178,4,371,4,6,4,10,4,14,4,6,4,38,4,86,4,6,4,375,4,22,4,6,4,46,4,10,4,6,4,74,4,381,4,6,4,10,4,82,4,6,4,22,4,34,4,6,4,58,4,14,4,6,4,389,4,10,4,6,4,166,4,391,4,6,4,10,4,393,4,6,4,26,4,122,4,6,4,14,4,134,4,6,4,397,4,10,4,6,4,142,4,14,4,6,4,10,4,26,4,6,4,403,4,74,4,6,4,22,4,407,4,6,4,409,4,10,4,6,4,14,4,411,4,6,4,10,4,415,4,6,4,417,4,14,4,6,4,146,4,298,4,6,4,202,4,10,4,6,4,26,4,22,4,6,4,10,4,421,4,6,4,14,4,38,4,6,4,427,4,431,4,6,4,22,4,10,4,6,4,34,4,437,4,6,4,10,4,439,4,6,4,441,4,443,4,6,4,158,4,445,4,6,4,14,4,10,4,6,4,218,4,94,4,6,4,10,4,14,4,6,4,58,4,451,4,6,4,26,4,457,4,6,4,274,4,10,4,6,4,22,4,206,4,6,4,10,4,34,4,6,4,74,4,26,4,6,4,461,4,14,4,6,4,463,4,10,4,6,4,106,4,86,4,6,4,10,4,38,4,6,4,34,4,22,4,6,4,14,4,226,4,6,4,334,4,10,4,6,4,46,4,14,4,6,4,10,4,262,4,6,4,477,4,194,4,6,4,122,4,481,4,6,4,254,4,10,4,6,4,14,4,26,4,6,4,10,4,58,4,6,4,485,4,14,4,6,4,134,4,22,4,6,4,38,4,10,4,6,4,493,4,118,4,6,4,10,4,499,4,6,4,14,4]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem rp428: sieveOK rows31 31 82161 23809 rp427:= by decide +kernel
set_option maxRecDepth 100000 in
theorem rp429 (j: ℕ) (lo: 768 ≤ j) (hi: j < 1152) (hp: (31*j+1).Prime) (hb: 31*j+1 < 82161) : covers rows31 (31*j+1) (31*j+1):= by
  have he: 23809+31*(j-768) = 31*j+1:= by omega
  exact he ▸ rp398 rp428 (j:=j-768) (by change j-768 < 384; omega) (he.symm ▸ hp) (he.symm ▸ hb)
def rp430: List ℕ:=[142,4,6,4,501,4,505,4,6,4,26,4,10,4,6,4,509,4,38,4,6,4,10,4,513,4,6,4,314,4,515,4,6,4,517,4,26,4,6,4,14,4,10,4,6,4,521,4,525,4,6,4,10,4,14,4,6,4,529,4,533,4,6,4,22,4,122,4,6,4,86,4,10,4,6,4,537,4,34,4,6,4,10,4,539,4,6,4,26,4,278,4,6,4,38,4,14,4,6,4,74,4,10,4,6,4,118,4,22,4,6,4,10,4,26,4,6,4,549,4,94,4,6,4,14,4,551,4,6,4,22,4,10,4,6,4,555,4,14,4,6,4,10,4,559,4,6,4,382,4,362,4,6,4,567,4,46,4,6,4,178,4,10,4,6,4,14,4,302,4,6,4,10,4,22,4,6,4,571,4,14,4,6,4,166,4,573,4,6,4,577,4,10,4,6,4,22,4,581,4,6,4,10,4,254,4,6,4,14,4,587,4,6,4,34,4,593,4,6,4,595,4,10,4,6,4,597,4,358,4,6,4,10,4,601,4,6,4,82,4,22,4,6,4,26,4,38,4,6,4,14,4,10,4,6,4,607,4,609,4,6,4,10,4,14,4,6,4,611,4,26,4,6,4,613,4,617,4,6,4,206,4,10,4,6,4,621,4,623,4,6,4,10,4,46,4,6,4,158,4,629,4,6,4,631,4,14,4,6,4,122,4,10,4,6,4,34,4,398,4,6,4,10,4,641,4,6,4,22,4,645,4,6,4,14,4,326,4,6,4,46,4,10,4,6,4,647,4,14,4,6,4,10,4,651,4,6,4,655,4,38,4,6,4,659,4,663,4,6,4,58,4,10,4,6,4,14,4,667,4,6,4,10,4]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem rp431: sieveOK rows31 31 82161 35713 rp430:= by decide +kernel
set_option maxRecDepth 100000 in
theorem rp432 (j: ℕ) (lo: 1152 ≤ j) (hi: j < 1536) (hp: (31*j+1).Prime) (hb: 31*j+1 < 82161) : covers rows31 (31*j+1) (31*j+1):= by
  have he: 35713+31*(j-1152) = 31*j+1:= by omega
  exact he ▸ rp398 rp431 (j:=j-1152) (by change j-1152 < 384; omega) (he.symm ▸ hp) (he.symm ▸ hb)
def rp433: List ℕ:=[34,4,6,4,671,4,14,4,6,4,22,4,74,4,6,4,26,4,10,4,6,4,675,4,274,4,6,4,10,4,86,4,6,4,14,4,679,4,6,4,681,4,26,4,6,4,683,4,10,4,6,4,38,4,22,4,6,4,10,4,687,4,6,4,386,4,691,4,6,4,693,4,158,4,6,4,14,4,10,4,6,4,697,4,699,4,6,4,10,4,14,4,6,4,26,4,703,4,6,4,82,4,34,4,6,4,218,4,10,4,6,4,94,4,709,4,6,4,10,4,22,4,6,4,711,4,134,4,6,4,715,4,14,4,6,4,34,4,10,4,6,4,22,4,721,4,6,4,10,4,723,4,6,4,725,4,727,4,6,4,14,4,729,4,6,4,38,4,10,4,6,4,26,4,14,4,6,4,10,4,731,4,6,4,142,4,22,4,6,4,735,4,737,4,6,4,741,4,10,4,6,4,14,4,34,4,6,4,10,4,226,4,6,4,747,4,14,4,6,4,751,4,755,4,6,4,759,4,10,4,6,4,46,4,74,4,6,4,10,4,763,4,6,4,14,4,767,4,6,4,26,4,22,4,6,4,146,4,10,4,6,4,278,4,82,4,6,4,10,4,771,4,6,4,22,4,26,4,6,4,38,4,775,4,6,4,14,4,10,4,6,4,122,4,779,4,6,4,10,4,14,4,6,4,781,4,34,4,6,4,178,4,118,4,6,4,789,4,10,4,6,4,478,4,46,4,6,4,10,4,791,4,6,4,58,4,262,4,6,4,22,4,14,4,6,4,82,4,10,4,6,4,214,4,26,4,6,4,10,4,106,4,6,4,799,4,801,4,6,4,14,4,805,4,6,4,809,4,10,4,6,4,74,4]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem rp434: sieveOK rows31 31 82161 47617 rp433:= by decide +kernel
set_option maxRecDepth 100000 in
theorem rp435 (j: ℕ) (lo: 1536 ≤ j) (hi: j < 1920) (hp: (31*j+1).Prime) (hb: 31*j+1 < 82161) : covers rows31 (31*j+1) (31*j+1):= by
  have he: 47617+31*(j-1536) = 31*j+1:= by omega
  exact he ▸ rp398 rp434 (j:=j-1536) (by change j-1536 < 384; omega) (he.symm ▸ hp) (he.symm ▸ hb)
def rp436: List ℕ:=[14,4,6,4,10,4,815,4,6,4,38,4,202,4,6,4,817,4,146,4,6,4,22,4,10,4,6,4,14,4,122,4,6,4,10,4,825,4,6,4,827,4,14,4,6,4,118,4,26,4,6,4,226,4,10,4,6,4,34,4,835,4,6,4,10,4,22,4,6,4,14,4,74,4,6,4,86,4,46,4,6,4,106,4,10,4,6,4,22,4,845,4,6,4,10,4,847,4,6,4,26,4,849,4,6,4,362,4,853,4,6,4,14,4,10,4,6,4,857,4,859,4,6,4,10,4,14,4,6,4,206,4,22,4,6,4,865,4,867,4,6,4,194,4,10,4,6,4,869,4,871,4,6,4,10,4,278,4,6,4,34,4,38,4,6,4,875,4,14,4,6,4,877,4,10,4,6,4,26,4,881,4,6,4,10,4,883,4,6,4,298,4,466,4,6,4,14,4,22,4,6,4,314,4,10,4,6,4,82,4,14,4,6,4,10,4,46,4,6,4,22,4,893,4,6,4,142,4,34,4,6,4,899,4,10,4,6,4,14,4,58,4,6,4,10,4,166,4,6,4,905,4,14,4,6,4,26,4,502,4,6,4,34,4,10,4,6,4,909,4,911,4,6,4,10,4,38,4,6,4,14,4,26,4,6,4,22,4,917,4,6,4,94,4,10,4,6,4,58,4,923,4,6,4,10,4,302,4,6,4,146,4,931,4,6,4,933,4,935,4,6,4,14,4,10,4,6,4,454,4,22,4,6,4,10,4,14,4,6,4,941,4,945,4,6,4,398,4,949,4,6,4,22,4,10,4,6,4,951,4,26,4,6,4,10,4,953,4,6,4,955,4,82,4,6,4,218,4,14,4,6,4,959,4]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem rp437: sieveOK rows31 31 82161 59521 rp436:= by decide +kernel
set_option maxRecDepth 100000 in
theorem rp438 (j: ℕ) (lo: 1920 ≤ j) (hi: j < 2304) (hp: (31*j+1).Prime) (hb: 31*j+1 < 82161) : covers rows31 (31*j+1) (31*j+1):= by
  have he: 59521+31*(j-1920) = 31*j+1:= by omega
  exact he ▸ rp398 rp437 (j:=j-1920) (by change j-1920 < 384; omega) (he.symm ▸ hp) (he.symm ▸ hb)
def rp439: List ℕ:=[10,4,6,4,961,4,38,4,6,4,10,4,22,4,6,4,46,4,965,4,6,4,14,4,971,4,6,4,26,4,10,4,6,4,22,4,14,4,6,4,10,4,977,4,6,4,526,4,34,4,6,4,983,4,26,4,6,4,74,4,10,4,6,4,14,4,985,4,6,4,10,4,146,4,6,4,178,4,14,4,6,4,34,4,362,4,6,4,58,4,10,4,6,4,158,4,94,4,6,4,10,4,989,4,6,4,14,4,46,4,6,4,993,4,995,4,6,4,997,4,10,4,6,4,999,4,142,4,6,4,10,4,26,4,6,4,1007,4,1009,4,6,4,382,4,22,4,6,4,14,4,10,4,6,4,46,4,1013,4,6,4,10,4,14,4,6,4,22,4,394,4,6,4,1019,4,1021,4,6,4,1023,4,10,4,6,4,26,4,1027,4,6,4,10,4,1029,4,6,4,38,4,1031,4,6,4,1033,4,14,4,6,4,86,4,10,4,6,4,1039,4,1041,4,6,4,10,4,1043,4,6,4,214,4,106,4,6,4,14,4,38,4,6,4,1049,4,10,4,6,4,1051,4,14,4,6,4,10,4,34,4,6,4,122,4,1055,4,6,4,26,4,1057,4,6,4,142,4,10,4,6,4,14,4,22,4,6,4,10,4,1063,4,6,4,34,4,14,4,6,4,46,4,86,4,6,4,22,4,10,4,6,4,1069,4,1073,4,6,4,10,4,1075,4,6,4,14,4,1081,4,6,4,254,4,514,4,6,4,278,4,10,4,6,4,106,4,446,4,6,4,10,4,22,4,6,4,226]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem rp440: sieveOK rows31 31 82161 71425 rp439:= by decide +kernel
set_option maxRecDepth 100000 in
theorem rp441 (j: ℕ) (lo: 2304 ≤ j) (hi: j < 2651) (hp: (31*j+1).Prime) (hb: 31*j+1 < 82161) : covers rows31 (31*j+1) (31*j+1):= by
  have he: 71425+31*(j-2304) = 31*j+1:= by omega
  exact he ▸ rp398 rp440 (j:=j-2304) (by change j-2304 < 347; omega) (he.symm ▸ hp) (he.symm ▸ hb)
theorem rp442 (j: ℕ) (lo: 0 ≤ j) (hi: j < 768) (hp: (31*j+1).Prime) (hb: 31*j+1 < 82161) : covers rows31 (31*j+1) (31*j+1):= by
  by_cases h: j < 384
  · exact rp423 j lo h hp hb
  · exact rp426 j (by omega) hi hp hb
theorem rp443 (j: ℕ) (lo: 768 ≤ j) (hi: j < 1536) (hp: (31*j+1).Prime) (hb: 31*j+1 < 82161) : covers rows31 (31*j+1) (31*j+1):= by
  by_cases h: j < 1152
  · exact rp429 j lo h hp hb
  · exact rp432 j (by omega) hi hp hb
theorem rp444 (j: ℕ) (lo: 1536 ≤ j) (hi: j < 2304) (hp: (31*j+1).Prime) (hb: 31*j+1 < 82161) : covers rows31 (31*j+1) (31*j+1):= by
  by_cases h: j < 1920
  · exact rp435 j lo h hp hb
  · exact rp438 j (by omega) hi hp hb
theorem rp445 (j: ℕ) (lo: 0 ≤ j) (hi: j < 1536) (hp: (31*j+1).Prime) (hb: 31*j+1 < 82161) : covers rows31 (31*j+1) (31*j+1):= by
  by_cases h: j < 768
  · exact rp442 j lo h hp hb
  · exact rp443 j (by omega) hi hp hb
theorem rp446 (j: ℕ) (lo: 1536 ≤ j) (hi: j < 2651) (hp: (31*j+1).Prime) (hb: 31*j+1 < 82161) : covers rows31 (31*j+1) (31*j+1):= by
  by_cases h: j < 2304
  · exact rp444 j lo h hp hb
  · exact rp441 j (by omega) hi hp hb
theorem rp447 (j: ℕ) (lo: 0 ≤ j) (hi: j < 2651) (hp: (31*j+1).Prime) (hb: 31*j+1 < 82161) : covers rows31 (31*j+1) (31*j+1):= by
  by_cases h: j < 1536
  · exact rp445 j lo h hp hb
  · exact rp446 j (by omega) hi hp hb
def rp448: List ℕ:=[4,9,4,6,4,10,4,26,4,6,4,14,4,15,4,6,4,17,4,19,4,6,4,23,4,10,4,6,4,25,4,27,4,6,4,10,4,22,4,6,4,31,4,58,4,6,4,37,4,41,4,6,4,14,4,10,4,6,4,22,4,34,4,6,4,10,4,14,4,6,4,46,4,47,4,6,4,51,4,74,4,6,4,38,4,10,4,6,4,57,4,61,4,6,4,10,4,63,4,6,4,58,4,22,4,6,4,67,4,14,4,6,4,69,4,10,4,6,4,73,4,38,4,6,4,10,4,77,4,6,4,79,4,83,4,6,4,14,4,87,4,6,4,89,4,10,4,6,4,91,4,14,4,6,4,10,4,118,4,6,4,95,4,26,4,6,4,82,4,22,4,6,4,105,4,10,4,6,4,14,4,111,4,6,4,10,4,113,4,6,4,22,4,14,4,6,4,34,4,117,4,6,4,121,4,10,4,6,4,46,4,125,4,6,4,10,4,58,4,6,4,14,4,106,4,6,4,74,4,131,4,6,4,135,4,10,4,6,4,86,4,26,4,6,4,10,4,137,4,6,4,146,4,139,4,6,4,22,4,143,4,6,4,14,4,10,4,6,4,147,4,149,4,6,4,10,4,14,4,6,4,153,4,155,4,6,4,158,4,178,4,6,4,26,4,10,4,6,4,34,4,22,4,6,4,10,4,163,4,6,4,38,4,165,4,6,4,167,4,14,4,6,4,22,4,10,4,6,4,106,4,82,4,6,4,10,4,173,4,6,4,175,4,177,4,6,4,14,4,38,4,6,4,181,4,10,4,6,4,183,4,14,4,6,4,10,4,22,4,6,4,26,4,189,4,6,4,193,4,197,4,6,4,199]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem rp449: sieveOK rows31 31 82161 30 rp448:= by decide +kernel
set_option maxRecDepth 100000 in
theorem rp450 (j: ℕ) (lo: 0 ≤ j) (hi: j < 384) (hp: (31*j+30).Prime) (hb: 31*j+30 < 82161) : covers rows31 (31*j+30) (31*j+30):= by
  have he: 30+31*(j-0) = 31*j+30:= by omega
  exact he ▸ rp398 rp449 (j:=j-0) (by change j-0 < 384; omega) (he.symm ▸ hp) (he.symm ▸ hb)
def rp451: List ℕ:=[4,10,4,6,4,14,4,58,4,6,4,10,4,26,4,6,4,34,4,14,4,6,4,205,4,142,4,6,4,82,4,10,4,6,4,94,4,206,4,6,4,10,4,209,4,6,4,14,4,22,4,6,4,213,4,46,4,6,4,215,4,10,4,6,4,26,4,217,4,6,4,10,4,219,4,6,4,221,4,38,4,6,4,178,4,34,4,6,4,14,4,10,4,6,4,229,4,134,4,6,4,10,4,14,4,6,4,202,4,231,4,6,4,86,4,22,4,6,4,34,4,10,4,6,4,239,4,118,4,6,4,10,4,241,4,6,4,22,4,74,4,6,4,26,4,14,4,6,4,249,4,10,4,6,4,38,4,106,4,6,4,10,4,255,4,6,4,142,4,26,4,6,4,14,4,259,4,6,4,261,4,10,4,6,4,265,4,14,4,6,4,10,4,38,4,6,4,269,4,86,4,6,4,22,4,275,4,6,4,279,4,10,4,6,4,14,4,283,4,6,4,10,4,94,4,6,4,122,4,14,4,6,4,291,4,293,4,6,4,46,4,10,4,6,4,118,4,22,4,6,4,10,4,301,4,6,4,14,4,305,4,6,4,106,4,309,4,6,4,22,4,10,4,6,4,82,4,313,4,6,4,10,4,315,4,6,4,74,4,34,4,6,4,319,4,214,4,6,4,14,4,10,4,6,4,146,4,38,4,6,4,10,4,14,4,6,4,94,4,278,4,6,4,34,4,26,4,6,4,333,4,10,4,6,4,22,4,337,4,6,4,10,4,339,4,6,4,341,4,122,4,6,4,345,4,14,4,6,4,349,4,10,4,6,4,134,4,355,4,6,4,10,4,357,4,6,4,26,4,22,4,6,4,14]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem rp452: sieveOK rows31 31 82161 11934 rp451:= by decide +kernel
set_option maxRecDepth 100000 in
theorem rp453 (j: ℕ) (lo: 384 ≤ j) (hi: j < 768) (hp: (31*j+30).Prime) (hb: 31*j+30 < 82161) : covers rows31 (31*j+30) (31*j+30):= by
  have he: 11934+31*(j-384) = 31*j+30:= by omega
  exact he ▸ rp398 rp452 (j:=j-384) (by change j-384 < 384; omega) (he.symm ▸ hp) (he.symm ▸ hb)
def rp454: List ℕ:=[4,365,4,6,4,367,4,10,4,6,4,369,4,14,4,6,4,10,4,26,4,6,4,373,4,302,4,6,4,58,4,377,4,6,4,379,4,10,4,6,4,14,4,383,4,6,4,10,4,385,4,6,4,166,4,14,4,6,4,387,4,22,4,6,4,206,4,10,4,6,4,26,4,86,4,6,4,10,4,194,4,6,4,14,4,46,4,6,4,395,4,106,4,6,4,399,4,10,4,6,4,298,4,401,4,6,4,10,4,34,4,6,4,38,4,134,4,6,4,405,4,94,4,6,4,14,4,10,4,6,4,46,4,413,4,6,4,10,4,14,4,6,4,34,4,58,4,6,4,22,4,38,4,6,4,419,4,10,4,6,4,254,4,334,4,6,4,10,4,423,4,6,4,425,4,26,4,6,4,429,4,14,4,6,4,433,4,10,4,6,4,435,4,22,4,6,4,10,4,74,4,6,4,58,4,218,4,6,4,14,4,34,4,6,4,22,4,10,4,6,4,447,4,14,4,6,4,10,4,449,4,6,4,178,4,453,4,6,4,455,4,262,4,6,4,34,4,10,4,6,4,14,4,26,4,6,4,10,4,22,4,6,4,459,4,14,4,6,4,46,4,206,4,6,4,465,4,10,4,6,4,22,4,467,4,6,4,10,4,469,4,6,4,14,4,471,4,6,4,473,4,82,4,6,4,26,4,10,4,6,4,475,4,34,4,6,4,10,4,58,4,6,4,479,4,22,4,6,4,202,4,26,4,6,4,14,4,10,4,6,4,38,4,483,4,6,4,10,4,14,4,6,4,487,4,489,4,6,4,146,4,46,4,6,4,491,4,10,4,6,4,495,4,497,4,6,4,10,4,38,4,6,4,26]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem rp455: sieveOK rows31 31 82161 23838 rp454:= by decide +kernel
set_option maxRecDepth 100000 in
theorem rp456 (j: ℕ) (lo: 768 ≤ j) (hi: j < 1152) (hp: (31*j+30).Prime) (hb: 31*j+30 < 82161) : covers rows31 (31*j+30) (31*j+30):= by
  have he: 23838+31*(j-768) = 31*j+30:= by omega
  exact he ▸ rp398 rp455 (j:=j-768) (by change j-768 < 384; omega) (he.symm ▸ hp) (he.symm ▸ hb)
def rp457: List ℕ:=[4,166,4,6,4,503,4,14,4,6,4,507,4,10,4,6,4,511,4,94,4,6,4,10,4,26,4,6,4,22,4,34,4,6,4,14,4,74,4,6,4,519,4,10,4,6,4,523,4,14,4,6,4,10,4,527,4,6,4,531,4,535,4,6,4,34,4,118,4,6,4,38,4,10,4,6,4,14,4,362,4,6,4,10,4,541,4,6,4,543,4,14,4,6,4,22,4,545,4,6,4,547,4,10,4,6,4,278,4,38,4,6,4,10,4,46,4,6,4,14,4,146,4,6,4,346,4,553,4,6,4,106,4,10,4,6,4,557,4,22,4,6,4,10,4,561,4,6,4,563,4,565,4,6,4,26,4,569,4,6,4,14,4,10,4,6,4,34,4,214,4,6,4,10,4,14,4,6,4,314,4,26,4,6,4,38,4,575,4,6,4,122,4,10,4,6,4,579,4,583,4,6,4,10,4,22,4,6,4,585,4,589,4,6,4,591,4,14,4,6,4,382,4,10,4,6,4,22,4,599,4,6,4,10,4,34,4,6,4,603,4,158,4,6,4,14,4,605,4,6,4,142,4,10,4,6,4,218,4,14,4,6,4,10,4,226,4,6,4,34,4,22,4,6,4,615,4,194,4,6,4,619,4,10,4,6,4,14,4,625,4,6,4,10,4,627,4,6,4,38,4,14,4,6,4,633,4,635,4,6,4,26,4,10,4,6,4,637,4,639,4,6,4,10,4,643,4,6,4,14,4,358,4,6,4,386,4,22,4,6,4,58,4,10,4,6,4,649,4,202,4,6,4,10,4,653,4,6,4,22,4,657,4,6,4,661,4,665,4,6,4,14,4,10,4,6,4,86,4,669,4,6,4,10]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem rp458: sieveOK rows31 31 82161 35742 rp457:= by decide +kernel
set_option maxRecDepth 100000 in
theorem rp459 (j: ℕ) (lo: 1152 ≤ j) (hi: j < 1536) (hp: (31*j+30).Prime) (hb: 31*j+30 < 82161) : covers rows31 (31*j+30) (31*j+30):= by
  have he: 35742+31*(j-1152) = 31*j+30:= by omega
  exact he ▸ rp398 rp458 (j:=j-1152) (by change j-1152 < 384; omega) (he.symm ▸ hp) (he.symm ▸ hb)
def rp460: List ℕ:=[4,14,4,6,4,26,4,46,4,6,4,94,4,673,4,6,4,134,4,10,4,6,4,74,4,82,4,6,4,10,4,26,4,6,4,677,4,118,4,6,4,22,4,14,4,6,4,685,4,10,4,6,4,46,4,34,4,6,4,10,4,689,4,6,4,106,4,38,4,6,4,14,4,58,4,6,4,695,4,10,4,6,4,26,4,14,4,6,4,10,4,218,4,6,4,701,4,74,4,6,4,705,4,707,4,6,4,22,4,10,4,6,4,14,4,166,4,6,4,10,4,206,4,6,4,713,4,14,4,6,4,58,4,717,4,6,4,719,4,10,4,6,4,38,4,46,4,6,4,10,4,22,4,6,4,14,4,34,4,6,4,26,4,302,4,6,4,202,4,10,4,6,4,22,4,146,4,6,4,10,4,38,4,6,4,733,4,26,4,6,4,34,4,739,4,6,4,14,4,10,4,6,4,743,4,745,4,6,4,10,4,14,4,6,4,749,4,22,4,6,4,753,4,757,4,6,4,298,4,10,4,6,4,761,4,326,4,6,4,10,4,765,4,6,4,74,4,58,4,6,4,86,4,14,4,6,4,38,4,10,4,6,4,769,4,26,4,6,4,10,4,82,4,6,4,773,4,106,4,6,4,14,4,22,4,6,4,777,4,10,4,6,4,34,4,14,4,6,4,10,4,454,4,6,4,22,4,783,4,6,4,785,4,787,4,6,4,26,4,10,4,6,4,14,4,394,4,6,4,10,4,158,4,6,4,793,4,14,4,6,4,795,4,26,4,6,4,797,4,10,4,6,4,82,4,178,4,6,4,10,4,34,4,6,4,14,4,803,4,6,4,22,4,807,4,6,4,811,4,10,4,6,4,106]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem rp461: sieveOK rows31 31 82161 47646 rp460:= by decide +kernel
set_option maxRecDepth 100000 in
theorem rp462 (j: ℕ) (lo: 1536 ≤ j) (hi: j < 1920) (hp: (31*j+30).Prime) (hb: 31*j+30 < 82161) : covers rows31 (31*j+30) (31*j+30):= by
  have he: 47646+31*(j-1536) = 31*j+30:= by omega
  exact he ▸ rp398 rp461 (j:=j-1536) (by change j-1536 < 384; omega) (he.symm ▸ hp) (he.symm ▸ hb)
def rp463: List ℕ:=[4,813,4,6,4,10,4,118,4,6,4,26,4,334,4,6,4,819,4,821,4,6,4,14,4,10,4,6,4,823,4,22,4,6,4,10,4,14,4,6,4,829,4,214,4,6,4,831,4,346,4,6,4,22,4,10,4,6,4,833,4,837,4,6,4,10,4,839,4,6,4,841,4,843,4,6,4,482,4,14,4,6,4,46,4,10,4,6,4,26,4,194,4,6,4,10,4,22,4,6,4,38,4,851,4,6,4,14,4,855,4,6,4,34,4,10,4,6,4,22,4,14,4,6,4,10,4,861,4,6,4,863,4,82,4,6,4,262,4,38,4,6,4,218,4,10,4,6,4,14,4,873,4,6,4,10,4,74,4,6,4,466,4,14,4,6,4,26,4,134,4,6,4,278,4,10,4,6,4,879,4,34,4,6,4,10,4,202,4,6,4,14,4,26,4,6,4,885,4,887,4,6,4,889,4,10,4,6,4,891,4,58,4,6,4,10,4,382,4,6,4,46,4,895,4,6,4,897,4,22,4,6,4,14,4,10,4,6,4,901,4,903,4,6,4,10,4,14,4,6,4,22,4,38,4,6,4,214,4,907,4,6,4,158,4,10,4,6,4,58,4,26,4,6,4,10,4,122,4,6,4,913,4,34,4,6,4,915,4,14,4,6,4,919,4,10,4,6,4,921,4,925,4,6,4,10,4,927,4,6,4,929,4,46,4,6,4,14,4,937,4,6,4,26,4,10,4,6,4,38,4,14,4,6,4,10,4,939,4,6,4,943,4,947,4,6,4,334,4,26,4,6,4,314,4,10,4,6,4,14,4,22,4,6,4,10,4,38,4,6,4,454,4,14,4,6,4,957,4,74,4,6,4,22]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem rp464: sieveOK rows31 31 82161 59550 rp463:= by decide +kernel
set_option maxRecDepth 100000 in
theorem rp465 (j: ℕ) (lo: 1920 ≤ j) (hi: j < 2304) (hp: (31*j+30).Prime) (hb: 31*j+30 < 82161) : covers rows31 (31*j+30) (31*j+30):= by
  have he: 59550+31*(j-1920) = 31*j+30:= by omega
  exact he ▸ rp398 rp464 (j:=j-1920) (by change j-1920 < 384; omega) (he.symm ▸ hp) (he.symm ▸ hb)
def rp466: List ℕ:=[4,10,4,6,4,202,4,963,4,6,4,10,4,362,4,6,4,14,4,967,4,6,4,969,4,973,4,6,4,975,4,10,4,6,4,34,4,158,4,6,4,10,4,22,4,6,4,979,4,981,4,6,4,134,4,298,4,6,4,14,4,10,4,6,4,22,4,46,4,6,4,10,4,14,4,6,4,82,4,526,4,6,4,987,4,86,4,6,4,94,4,10,4,6,4,26,4,38,4,6,4,10,4,34,4,6,4,991,4,22,4,6,4,46,4,14,4,6,4,326,4,10,4,6,4,1001,4,1003,4,6,4,10,4,1005,4,6,4,34,4,478,4,6,4,14,4,106,4,6,4,254,4,10,4,6,4,1011,4,14,4,6,4,10,4,1015,4,6,4,1017,4,542,4,6,4,26,4,22,4,6,4,1025,4,10,4,6,4,14,4,134,4,6,4,10,4,422,4,6,4,22,4,14,4,6,4,1035,4,34,4,6,4,1037,4,10,4,6,4,382,4,74,4,6,4,10,4,1045,4,6,4,14,4,1047,4,6,4,58,4,142,4,6,4,34,4,10,4,6,4,274,4,1053,4,6,4,10,4,358,4,6,4,86,4,122,4,6,4,22,4,1059,4,6,4,14,4,10,4,6,4,1061,4,26,4,6,4,10,4,14,4,6,4,38,4,194,4,6,4,1065,4,1067,4,6,4,178,4,10,4,6,4,1071,4,22,4,6,4,10,4,1077,4,6,4,1079,4,1083,4,6,4,82,4,14,4,6,4,22,4,10,4,6,4,1085,4,1087,4,6,4,10,4,46,4,6,0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem rp467: sieveOK rows31 31 82161 71454 rp466:= by decide +kernel
set_option maxRecDepth 100000 in
theorem rp468 (j: ℕ) (lo: 2304 ≤ j) (hi: j < 2651) (hp: (31*j+30).Prime) (hb: 31*j+30 < 82161) : covers rows31 (31*j+30) (31*j+30):= by
  have he: 71454+31*(j-2304) = 31*j+30:= by omega
  exact he ▸ rp398 rp467 (j:=j-2304) (by change j-2304 < 347; omega) (he.symm ▸ hp) (he.symm ▸ hb)
theorem rp469 (j: ℕ) (lo: 0 ≤ j) (hi: j < 768) (hp: (31*j+30).Prime) (hb: 31*j+30 < 82161) : covers rows31 (31*j+30) (31*j+30):= by
  by_cases h: j < 384
  · exact rp450 j lo h hp hb
  · exact rp453 j (by omega) hi hp hb
theorem rp470 (j: ℕ) (lo: 768 ≤ j) (hi: j < 1536) (hp: (31*j+30).Prime) (hb: 31*j+30 < 82161) : covers rows31 (31*j+30) (31*j+30):= by
  by_cases h: j < 1152
  · exact rp456 j lo h hp hb
  · exact rp459 j (by omega) hi hp hb
theorem rp471 (j: ℕ) (lo: 1536 ≤ j) (hi: j < 2304) (hp: (31*j+30).Prime) (hb: 31*j+30 < 82161) : covers rows31 (31*j+30) (31*j+30):= by
  by_cases h: j < 1920
  · exact rp462 j lo h hp hb
  · exact rp465 j (by omega) hi hp hb
theorem rp472 (j: ℕ) (lo: 0 ≤ j) (hi: j < 1536) (hp: (31*j+30).Prime) (hb: 31*j+30 < 82161) : covers rows31 (31*j+30) (31*j+30):= by
  by_cases h: j < 768
  · exact rp469 j lo h hp hb
  · exact rp470 j (by omega) hi hp hb
theorem rp473 (j: ℕ) (lo: 1536 ≤ j) (hi: j < 2651) (hp: (31*j+30).Prime) (hb: 31*j+30 < 82161) : covers rows31 (31*j+30) (31*j+30):= by
  by_cases h: j < 2304
  · exact rp471 j lo h hp hb
  · exact rp468 j (by omega) hi hp hb
theorem rp474 (j: ℕ) (lo: 0 ≤ j) (hi: j < 2651) (hp: (31*j+30).Prime) (hb: 31*j+30 < 82161) : covers rows31 (31*j+30) (31*j+30):= by
  by_cases h: j < 1536
  · exact rp472 j lo h hp hb
  · exact rp473 j (by omega) hi hp hb

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def powOK (p B: ℕ) (rs: List Row) (q f: ℕ) : Bool :=
  decide (¬ q.Prime ∨ f ≤ 1 ∨ B ≤ q^f ∨ q^(f*2)%p ≠ 1) || covers rs q (q^f)
lemma rp475 {p B q f: ℕ} {rs: List Row} [Fact p.Prime] (h: powOK p B rs q f) (hq: q.Prime) (hf: 1 < f) (hb: q^f < B) (hz: (q: ZMod p)^(f*2)=1) : covers rs q (q^f):= by
  rcases Bool.or_eq_true_iff.mp h with h|h
  · have he: (q^(f*2))%p=1:= by
      have hz' : ((q^(f*2) : ℕ) : ZMod p) = 1:= by simpa using hz
      have:=congrArg ZMod.val hz'
      simpa only [ZMod.val_natCast,ZMod.val_one] using this
    rcases of_decide_eq_true h with hn|hn|hn|hn
    · contradiction
    · omega
    · omega
    · contradiction
  · exact h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem powTab29: (List.range 159).all (fun q => (List.range 15).all (powOK 29 25131 rows29 q)):= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem powTab31: (List.range 287).all (fun q => (List.range 17).all (powOK 31 82161 rows31 q)):= by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem cover29 (q f: ℕ) (hq: q.Prime) (hf: 0 < f) (hlt: q^f < 25131) (hh: q = 29 ∨ (q: ZMod 29)^(f*2)=1) : covers rows29 q (q^f):= by
  letI: Fact (Nat.Prime 29):=⟨by decide⟩
  have hle:=Nat.le_self_pow hf.ne' q
  rcases hh with rfl | hs
  · obtain ⟨r,hr,hv⟩:=List.any_eq_true.mp (show covers rows29 29 29 by decide +kernel)
    obtain ⟨hd,hN⟩:=of_decide_eq_true hv
    exact List.any_eq_true.mpr ⟨r,hr,decide_eq_true (And.intro hd (hN.trans hle))⟩
  by_cases h1: f = 1
  · subst f; rw [pow_one] at hlt ⊢; rw [one_mul] at hs
    rcases sq_eq_one_iff.mp hs with h|h
    · have hh:=congrArg ZMod.val h; rw [ZMod.val_natCast] at hh; change q%29=1 at hh
      have eq: 29*(q/29)+1=q:= by omega
      exact eq ▸ rp409 (q/29) (Nat.zero_le _) (by omega) (eq.symm ▸ hq) (eq.symm ▸ hlt)
    · have hh:=congrArg ZMod.val h; rw [ZMod.val_natCast] at hh; change q%29=28 at hh
      have eq: 29*(q/29)+28=q:= by omega
      exact eq ▸ rp420 (q/29) (Nat.zero_le _) (by omega) (eq.symm ▸ hq) (eq.symm ▸ hlt)
  · have h2:=Nat.pow_le_pow_right hq.pos (show 2 ≤ f by omega)
    have ha: q < 159:= by by_contra! hh; have:=Nat.pow_le_pow_left hh 2; omega
    have hb: f < 15:= by by_contra! hh; have:=(Nat.pow_le_pow_left hq.two_le 15).trans (Nat.pow_le_pow_right hq.pos hh); omega
    have hqtab:=List.all_eq_true.mp powTab29 q (List.mem_range.mpr ha)
    exact rp475 (List.all_eq_true.mp hqtab f (List.mem_range.mpr hb)) hq (by omega) hlt hs
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem cover31 (q f: ℕ) (hq: q.Prime) (hf: 0 < f) (hlt: q^f < 82161) (hh: q = 31 ∨ (q: ZMod 31)^(f*2)=1) : covers rows31 q (q^f):= by
  letI: Fact (Nat.Prime 31):=⟨by decide⟩
  have hle:=Nat.le_self_pow hf.ne' q
  rcases hh with rfl | hs
  · obtain ⟨r,hr,hv⟩:=List.any_eq_true.mp (show covers rows31 31 31 by decide +kernel)
    obtain ⟨hd,hN⟩:=of_decide_eq_true hv
    exact List.any_eq_true.mpr ⟨r,hr,decide_eq_true (And.intro hd (hN.trans hle))⟩
  by_cases h1: f = 1
  · subst f; rw [pow_one] at hlt ⊢; rw [one_mul] at hs
    rcases sq_eq_one_iff.mp hs with h|h
    · have hh:=congrArg ZMod.val h; rw [ZMod.val_natCast] at hh; change q%31=1 at hh
      have eq: 31*(q/31)+1=q:= by omega
      exact eq ▸ rp447 (q/31) (Nat.zero_le _) (by omega) (eq.symm ▸ hq) (eq.symm ▸ hlt)
    · have hh:=congrArg ZMod.val h; rw [ZMod.val_natCast] at hh; change q%31=30 at hh
      have eq: 31*(q/31)+30=q:= by omega
      exact eq ▸ rp474 (q/31) (Nat.zero_le _) (by omega) (eq.symm ▸ hq) (eq.symm ▸ hlt)
  · have h2:=Nat.pow_le_pow_right hq.pos (show 2 ≤ f by omega)
    have ha: q < 287:= by by_contra! hh; have:=Nat.pow_le_pow_left hh 2; omega
    have hb: f < 17:= by by_contra! hh; have:=(Nat.pow_le_pow_left hq.two_le 17).trans (Nat.pow_le_pow_right hq.pos hh); omega
    have hqtab:=List.all_eq_true.mp powTab31 q (List.mem_range.mpr ha)
    exact rp475 (List.all_eq_true.mp hqtab f (List.mem_range.mpr hb)) hq (by omega) hlt hs
end SReg.Cert.OneTable
end

section

namespace StickTest

open NumberField IsCyclotomicExtension Ideal Polynomial Finset UniqueFactorizationMonoid

/-! ### Part 1: Base-q digit sum, Lucas non-divisibility, and telescoping formula -/
section Digits

def digitSum (q : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 =>
    if h : 1 < q then
      (n + 1) % q + digitSum q ((n + 1) / q)
    else 0
termination_by n => n
decreasing_by exact Nat.div_lt_self (Nat.succ_pos n) h

lemma digitSum_zero (q : ℕ) : digitSum q 0 = 0 := by unfold digitSum; rfl

lemma digitSum_eq (q : ℕ) (hq : 1 < q) (n : ℕ) :
    digitSum q n = if n = 0 then 0 else n % q + digitSum q (n / q) := by
  cases n with
  | zero => simp [digitSum_zero]
  | succ k => rw [digitSum]; simp [hq]

lemma digitSum_sub_self (q f : ℕ) (hq : 1 < q) (n : ℕ) (hn : n < q ^ f) :
    digitSum q n + digitSum q (q ^ f - 1 - n) = f * (q - 1) := by
  induction f generalizing n with
  | zero =>
    simp only [pow_zero] at hn ⊢
    have : n = 0 := by omega
    subst this; simp [digitSum_zero]
  | succ f ih =>
    have hq0 : 0 < q := by omega
    have hqf : 1 ≤ q ^ f := Nat.one_le_pow f q hq0
    have h2 : n % q < q := Nat.mod_lt n hq0
    have h3 : n / q < q ^ f := (Nat.div_lt_iff_lt_mul hq0).mpr (by simpa [pow_succ] using hn)
    have h1 : n = n / q * q + n % q := (Nat.div_add_mod' n q).symm
    have hqfs : q ^ (f + 1) = q ^ f * q := pow_succ q f
    have hsub : q ^ (f + 1) - 1 - n = q * (q ^ f - 1 - n / q) + (q - 1 - n % q) := by
      have hA : (q ^ f - 1 - n / q) * q + (n / q) * q = (q ^ f - 1) * q := by
        rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
      have hB : (q ^ f - 1) * q + q = q ^ (f + 1) := by
        rw [hqfs, ← Nat.add_one_mul, Nat.sub_add_cancel hqf]
      have hC : q * (q ^ f - 1 - n / q) = (q ^ f - 1 - n / q) * q := mul_comm _ _
      omega
    have hlt_rem : q - 1 - n % q < q := by omega
    have hmod : (q ^ (f + 1) - 1 - n) % q = q - 1 - n % q := by
      rw [hsub, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt_rem]
    have hdiv : (q ^ (f + 1) - 1 - n) / q = q ^ f - 1 - n / q := by
      rw [hsub, Nat.mul_add_div hq0, Nat.div_eq_of_lt hlt_rem, add_zero]
    have h_ih := ih (n / q) h3
    have hdn : digitSum q n = n % q + digitSum q (n / q) := by
      by_cases hn0 : n = 0
      · subst hn0; simp [digitSum_zero]
      · rw [digitSum_eq q hq n, if_neg hn0]
    have hdc : digitSum q (q ^ (f + 1) - 1 - n) = (q - 1 - n % q) + digitSum q (q ^ f - 1 - n / q) := by
      by_cases hc0 : q ^ (f + 1) - 1 - n = 0
      · rw [hc0, digitSum_zero]
        have hcm : (q ^ (f + 1) - 1 - n) % q = 0 := by rw [hc0]; simp
        have hcd : (q ^ (f + 1) - 1 - n) / q = 0 := by rw [hc0]; simp
        rw [hmod] at hcm; rw [hdiv] at hcd
        rw [hcm, hcd, digitSum_zero]
      · rw [digitSum_eq q hq _, if_neg hc0, hmod, hdiv]
    rw [hdn, hdc]
    have : (f + 1) * (q - 1) = f * (q - 1) + (q - 1) := by ring
    omega

lemma not_dvd_choose_of_digits_le (q : ℕ) [hq : Fact q.Prime] :
    ∀ m N : ℕ, (∀ i, (m / q ^ i) % q ≤ (N / q ^ i) % q) → ¬ q ∣ N.choose m := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro N hd
    by_cases hm : m = 0
    · subst hm; simp [hq.out.not_dvd_one]
    · have hluc := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := N) (k := m) (p := q)
      rw [Nat.dvd_iff_mod_eq_zero, hluc, ← Nat.dvd_iff_mod_eq_zero, hq.out.dvd_mul]
      push Not
      constructor
      · have h0 := hd 0
        simp only [pow_zero, Nat.div_one] at h0
        have hlt : N % q < q := Nat.mod_lt N hq.out.pos
        intro hdiv
        have hfac : (N % q).choose (m % q) ∣ (N % q).factorial := by
          refine ⟨(m % q).factorial * (N % q - m % q).factorial, ?_⟩
          rw [← mul_assoc]; exact (Nat.choose_mul_factorial_mul_factorial h0).symm
        have := dvd_trans hdiv hfac
        rw [hq.out.dvd_factorial] at this
        omega
      · apply ih (m / q) (Nat.div_lt_self (Nat.pos_of_ne_zero hm) hq.out.one_lt) (N / q)
        intro i
        have hi := hd (i + 1)
        simpa [pow_succ', Nat.div_div_eq_div_mul] using hi

lemma digitSum_pos_iff (q : ℕ) (hq : 1 < q) (n : ℕ) : 0 < digitSum q n ↔ 0 < n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · subst hn; simp [digitSum_zero]
    · rw [digitSum_eq q hq n, if_neg hn]
      constructor
      · intro _; omega
      · intro hpos
        by_cases hmod : n % q = 0
        · have hdiv : 0 < n / q := Nat.div_pos (Nat.le_of_dvd hpos (Nat.dvd_of_mod_eq_zero hmod)) (by omega)
          have := (ih (n / q) (Nat.div_lt_self hpos hq)).mpr hdiv
          omega
        · omega

lemma exists_digit_pos (q : ℕ) (hq : 1 < q) {n : ℕ} (hn : 0 < n) :
    ∃ j, 0 < (n / q ^ j) % q := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h0 : n % q = 0
    · have hdiv : 0 < n / q := Nat.div_pos (Nat.le_of_dvd hn (Nat.dvd_of_mod_eq_zero h0)) (by omega)
      obtain ⟨j, hj⟩ := ih (n / q) (Nat.div_lt_self hn hq) hdiv
      refine ⟨j + 1, ?_⟩
      simpa [pow_succ', Nat.div_div_eq_div_mul] using hj
    · exact ⟨0, by simp; omega⟩

lemma digitSum_sub_pow (q : ℕ) (hq : 1 < q) (n j : ℕ) (h : 0 < (n / q ^ j) % q) :
    q ^ j ≤ n ∧ digitSum q (n - q ^ j) + 1 = digitSum q n ∧
      (∀ i, ((n - q ^ j) / q ^ i) % q = if i = j then (n / q ^ j) % q - 1 else (n / q ^ i) % q) := by
  have hle : q ^ j ≤ n := by
    by_contra hlt; push Not at hlt
    rw [Nat.div_eq_of_lt hlt, Nat.zero_mod] at h; omega
  have hdig : ∀ i, ((n - q ^ j) / q ^ i) % q = if i = j then (n / q ^ j) % q - 1 else (n / q ^ i) % q := by
    induction j generalizing n with
    | zero =>
      intro i
      simp only [pow_zero, Nat.div_one] at h hle ⊢
      have hq0 : 0 < q := by omega
      have h1 : n = q * (n / q) + n % q := (Nat.div_add_mod n q).symm
      have h2 : n % q < q := Nat.mod_lt n hq0
      have hlt_r : n % q - 1 < q := by omega
      have hsub : n - 1 = q * (n / q) + (n % q - 1) := by omega
      cases i with
      | zero =>
        simp only [pow_zero, Nat.div_one, ↓reduceIte]
        rw [hsub, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt_r]
      | succ i =>
        simp only [Nat.succ_ne_zero, ↓reduceIte]
        have hdiv : (n - 1) / q = n / q := by
          rw [hsub, Nat.mul_add_div hq0, Nat.div_eq_of_lt hlt_r, add_zero]
        rw [pow_succ', ← Nat.div_div_eq_div_mul, hdiv, Nat.div_div_eq_div_mul, ← pow_succ']
    | succ j ih =>
      intro i
      have hq0 : 0 < q := by omega
      have hqj : q ^ (j + 1) = q * q ^ j := pow_succ' q j
      have h' : 0 < ((n / q) / q ^ j) % q := by rwa [Nat.div_div_eq_div_mul, ← hqj]
      have hle' : q ^ j ≤ n / q := by
        rw [Nat.le_div_iff_mul_le hq0]; linarith [hqj, hle]
      have hsub1 : n - q ^ (j + 1) = q * (n / q - q ^ j) + n % q := by
        have h1 : n = q * (n / q) + n % q := (Nat.div_add_mod n q).symm
        have hmul : q * (n / q - q ^ j) + q * q ^ j = q * (n / q) := by
          rw [← Nat.mul_add, Nat.sub_add_cancel hle']
        omega
      have hdiv1 : (n - q ^ (j + 1)) / q = n / q - q ^ j := by
        rw [hsub1, Nat.mul_add_div hq0, Nat.div_eq_of_lt (Nat.mod_lt n hq0), add_zero]
      have hmod1 : (n - q ^ (j + 1)) % q = n % q := by
        rw [hsub1, Nat.mul_add_mod, Nat.mod_eq_of_lt (Nat.mod_lt n hq0)]
      cases i with
      | zero => simp [hmod1]
      | succ i =>
        have hi := ih (n / q) h' hle' i
        rw [pow_succ' q i, ← Nat.div_div_eq_div_mul, hdiv1, hi]
        by_cases heq : i = j
        · subst heq
          simp only [↓reduceIte, Nat.div_div_eq_div_mul, ← hqj]
        · have heq' : i + 1 ≠ j + 1 := by omega
          simp only [if_neg heq, if_neg heq', Nat.div_div_eq_div_mul, ← pow_succ']
  refine ⟨hle, ?_, hdig⟩
  clear hdig
  induction j generalizing n with
  | zero =>
    simp only [pow_zero, Nat.div_one] at h hle ⊢
    have hq0 : 0 < q := by omega
    have h1 : n = q * (n / q) + n % q := (Nat.div_add_mod n q).symm
    have h2 : n % q < q := Nat.mod_lt n hq0
    have hlt_r : n % q - 1 < q := by omega
    have hsub : n - 1 = q * (n / q) + (n % q - 1) := by omega
    have hdiv : (n - 1) / q = n / q := by
      rw [hsub, Nat.mul_add_div hq0, Nat.div_eq_of_lt hlt_r, add_zero]
    have hmod : (n - 1) % q = n % q - 1 := by
      rw [hsub, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt_r]
    rw [digitSum_eq q hq n, if_neg (by omega)]
    by_cases hm : n - 1 = 0
    · rw [hm, digitSum_zero]
      have : n = 1 := by omega
      subst this; simp [Nat.mod_eq_of_lt hq, Nat.div_eq_of_lt hq, digitSum_zero]
    · rw [digitSum_eq q hq (n - 1), if_neg hm, hmod, hdiv]; omega
  | succ j ih =>
    have hq0 : 0 < q := by omega
    have hqj : q ^ (j + 1) = q * q ^ j := pow_succ' q j
    have h' : 0 < ((n / q) / q ^ j) % q := by rwa [Nat.div_div_eq_div_mul, ← hqj]
    have hle' : q ^ j ≤ n / q := by rw [Nat.le_div_iff_mul_le hq0]; linarith [hqj, hle]
    have hsub1 : n - q ^ (j + 1) = q * (n / q - q ^ j) + n % q := by
      have h1 : n = q * (n / q) + n % q := (Nat.div_add_mod n q).symm
      have hmul : q * (n / q - q ^ j) + q * q ^ j = q * (n / q) := by
        rw [← Nat.mul_add, Nat.sub_add_cancel hle']
      omega
    have hdiv1 : (n - q ^ (j + 1)) / q = n / q - q ^ j := by
      rw [hsub1, Nat.mul_add_div hq0, Nat.div_eq_of_lt (Nat.mod_lt n hq0), add_zero]
    have hmod1 : (n - q ^ (j + 1)) % q = n % q := by
      rw [hsub1, Nat.mul_add_mod, Nat.mod_eq_of_lt (Nat.mod_lt n hq0)]
    have hih := ih (n / q) h' hle'
    have hnpos : n ≠ 0 := by
      have : 0 < q ^ (j + 1) := pow_pos hq0 (j + 1); omega
    rw [digitSum_eq q hq n, if_neg hnpos]
    by_cases hz : n - q ^ (j + 1) = 0
    · rw [hz, digitSum_zero]
      have hdiv0 : n / q - q ^ j = 0 := by rw [← hdiv1, hz]; simp
      have hmod0 : n % q = 0 := by rw [← hmod1, hz]; simp
      rw [hdiv0, digitSum_zero] at hih
      rw [hmod0, ← hih]
    · rw [digitSum_eq q hq (n - q ^ (j + 1)), if_neg hz, hmod1, hdiv1]; omega

lemma digitSum_mul_div_prime (q f p a : ℕ) (hq : 1 < q) (hp : 0 < p) (ha : a < p)
    (hdvd : p ∣ q ^ f - 1) :
    p * digitSum q (a * ((q ^ f - 1) / p)) = (q - 1) * ∑ i ∈ Finset.range f, (q ^ i * a) % p := by
  have aux : ∀ k : ℕ, (∀ i < k, (q * ((q ^ i * a) % p)) / p < q) ∧
      p * (∑ i ∈ Finset.range k, ((q * ((q ^ i * a) % p)) / p) * q ^ (k - 1 - i)) + (q ^ k * a) % p = a * q ^ k := by
    intro k
    refine ⟨fun i _ => ?_, ?_⟩
    · rw [Nat.div_lt_iff_lt_mul hp]
      exact Nat.mul_lt_mul_of_pos_left (Nat.mod_lt _ hp) (by omega)
    · induction k with
      | zero => simp [Nat.mod_eq_of_lt ha]
      | succ k ih =>
        rw [Finset.sum_range_succ]
        have hsub : ∀ i ∈ Finset.range k, k + 1 - 1 - i = (k - 1 - i) + 1 := by
          intro i hi; rw [Finset.mem_range] at hi; omega
        have hsum : ∑ i ∈ Finset.range k, (q * ((q ^ i * a) % p) / p) * q ^ (k + 1 - 1 - i) =
            (∑ i ∈ Finset.range k, (q * ((q ^ i * a) % p) / p) * q ^ (k - 1 - i)) * q := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [hsub i hi, pow_succ, mul_assoc]
        rw [hsum, show k + 1 - 1 - k = 0 by omega, pow_zero, mul_one]
        have hmod : q * ((q ^ k * a) % p) = p * (q * ((q ^ k * a) % p) / p) + (q * ((q ^ k * a) % p)) % p :=
          (Nat.div_add_mod _ _).symm
        have hmod2 : (q * ((q ^ k * a) % p)) % p = (q ^ (k + 1) * a) % p := by
          rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, pow_succ', mul_assoc]
        rw [hmod2] at hmod
        have hpow : a * q ^ (k + 1) = a * q ^ k * q := by ring
        rw [hpow, ← ih]
        linarith
  have hdigits : ∀ (k : ℕ) (d : ℕ → ℕ), (∀ i < k, d i < q) →
      digitSum q (∑ i ∈ Finset.range k, d i * q ^ (k - 1 - i)) = ∑ i ∈ Finset.range k, d i := by
    intro k
    induction k with
    | zero => intro d _; simp [digitSum_zero]
    | succ k ih =>
      intro d hd
      rw [Finset.sum_range_succ]
      have hsub : ∀ i ∈ Finset.range k, k + 1 - 1 - i = (k - 1 - i) + 1 := by
        intro i hi; rw [Finset.mem_range] at hi; omega
      set S := ∑ i ∈ Finset.range k, d i * q ^ (k - 1 - i)
      have hsum : ∑ i ∈ Finset.range k, d i * q ^ (k + 1 - 1 - i) = S * q := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [hsub i hi, pow_succ, mul_assoc]
      rw [hsum, show k + 1 - 1 - k = 0 by omega, pow_zero, mul_one]
      have hdk : d k < q := hd k (Nat.lt_succ_self k)
      have hq0 : 0 < q := by omega
      have hmod : (S * q + d k) % q = d k := by
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hdk]
      have hdiv : (S * q + d k) / q = S := by
        rw [mul_comm S q, Nat.mul_add_div hq0, Nat.div_eq_of_lt hdk, add_zero]
      have hih : digitSum q S = ∑ i ∈ Finset.range k, d i :=
        ih d (fun i hi => hd i (Nat.lt_succ_of_lt hi))
      rw [Finset.sum_range_succ]
      by_cases hz : S * q + d k = 0
      · have hS0 : S = 0 := by nlinarith
        have hdk0 : d k = 0 := by omega
        rw [hz, digitSum_zero, hdk0, add_zero, ← hih, hS0, digitSum_zero]
      · rw [digitSum_eq q hq _, if_neg hz, hmod, hdiv, hih, add_comm]
  obtain ⟨hd, heq⟩ := aux f
  have hmodf : (q ^ f * a) % p = a := by
    obtain ⟨t, ht⟩ := hdvd
    have hqf1 : 1 ≤ q ^ f := Nat.one_le_pow f q (by omega)
    have hqf : q ^ f = p * t + 1 := by omega
    rw [hqf, add_mul, one_mul, mul_assoc, Nat.mul_add_mod, Nat.mod_eq_of_lt ha]
  rw [hmodf] at heq
  have hval : ∑ i ∈ Finset.range f, (q * ((q ^ i * a) % p) / p) * q ^ (f - 1 - i) = a * ((q ^ f - 1) / p) := by
    have hqf1 : 1 ≤ q ^ f := Nat.one_le_pow f q (by omega)
    have hmul : p * (a * ((q ^ f - 1) / p)) = a * (q ^ f - 1) := by
      rw [mul_left_comm, Nat.mul_div_cancel' hdvd]
    have h1 : p * (∑ i ∈ Finset.range f, (q * ((q ^ i * a) % p) / p) * q ^ (f - 1 - i)) = a * (q ^ f - 1) := by
      have : a * q ^ f = a * (q ^ f - 1) + a := by
        rw [Nat.mul_sub_left_distrib, mul_one]; omega
      omega
    exact Nat.eq_of_mul_eq_mul_left hp (h1.trans hmul.symm)
  rw [← hval, hdigits f _ hd]
  have hstep : ∀ i ∈ Finset.range f, p * (q * ((q ^ i * a) % p) / p) + (q ^ (i + 1) * a) % p =
      q * ((q ^ i * a) % p) := by
    intro i _
    have h1 := (Nat.div_add_mod (q * ((q ^ i * a) % p)) p)
    have h2 : (q * ((q ^ i * a) % p)) % p = (q ^ (i + 1) * a) % p := by
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, pow_succ', mul_assoc]
    omega
  have htot := Finset.sum_congr rfl hstep
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at htot
  have hshift : ∑ i ∈ Finset.range f, (q ^ (i + 1) * a) % p = ∑ i ∈ Finset.range f, (q ^ i * a) % p := by
    cases f with
    | zero => simp
    | succ k =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ', hmodf, pow_zero, one_mul, Nat.mod_eq_of_lt ha]
  rw [hshift] at htot
  set B := ∑ i ∈ Finset.range f, (q ^ i * a) % p
  have hqB : q * B = (q - 1) * B + B := by
    have : (q - 1) + 1 = q := by omega
    conv_lhs => rw [← this, add_mul, one_mul]
  omega

end Digits

/-! ### Part 2: Finite field power sums & Gauss/Jacobi valuation in a Dedekind domain -/
section GaussVal

lemma sum_pow_finiteField {F : Type*} [Field F] [Fintype F] {d : ℕ} (hd : 0 < d) :
    (∑ x : F, x ^ d) = if (Fintype.card F - 1) ∣ d then -1 else 0 := by
  classical
  have h0 : (0 : F) ^ d = 0 := zero_pow hd.ne'
  have hsum : ∑ x : F, x ^ d = ∑ u : Fˣ, (u : F) ^ d := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : F)), h0, add_zero]
    refine Finset.sum_bij (fun (x : F) hx => Units.mk0 x (Finset.ne_of_mem_erase hx))
      (fun _ _ => Finset.mem_univ _)
      (fun a₁ ha₁ a₂ ha₂ h => by simpa [Units.ext_iff] using h)
      (fun u _ => ⟨u, Finset.mem_erase.mpr ⟨u.ne_zero, Finset.mem_univ _⟩, by ext; rfl⟩)
      (fun _ _ => rfl)
  rw [hsum]
  split_ifs with hdvd
  · have h1 : ∀ u : Fˣ, (u : F) ^ d = 1 := by
      intro u
      obtain ⟨k, rfl⟩ := hdvd
      rw [pow_mul, ← Units.val_pow_eq_pow_val, ← Fintype.card_units, pow_card_eq_one,
        Units.val_one, one_pow]
    simp only [h1, Finset.sum_const, Finset.card_univ, Fintype.card_units, nsmul_eq_mul, mul_one]
    have hcard0 : (Fintype.card F : F) = 0 := by
      obtain ⟨p, _, n, hp, hn⟩ := FiniteField.card' F
      rw [hn, Nat.cast_pow, CharP.cast_eq_zero F p, zero_pow n.ne_zero]
    rw [Nat.cast_sub Fintype.card_pos, hcard0, Nat.cast_one, zero_sub]
  · obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
    have hgn : (g : F) ^ d ≠ 1 := by
      intro h
      apply hdvd
      have hord : orderOf g = Fintype.card F - 1 := by
        rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, Fintype.card_units]
      rw [← hord, orderOf_dvd_iff_pow_eq_one]
      ext; simpa using h
    have hmul : (g : F) ^ d * ∑ u : Fˣ, (u : F) ^ d = ∑ u : Fˣ, (u : F) ^ d := by
      rw [Finset.mul_sum]
      refine Fintype.sum_bijective (fun u : Fˣ => g * u) (Group.mulLeft_bijective g) _ _ fun u => ?_
      simp [mul_pow]
    have : ((g : F) ^ d - 1) * ∑ u : Fˣ, (u : F) ^ d = 0 := by linear_combination hmul
    exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hgn)

lemma sum_pow_mul_one_sub_pow {F : Type*} [Field F] [Fintype F] {a b : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hab : a + b < Fintype.card F - 1) :
    (∑ x : F, x ^ (Fintype.card F - 1 - a) * (1 - x) ^ (Fintype.card F - 1 - b)) =
      -((-1 : F) ^ a * ((Fintype.card F - 1 - b).choose a : F)) := by
  set Q1 := Fintype.card F - 1
  have h1 : ∀ x : F, (1 - x) ^ (Q1 - b) = ∑ k ∈ Finset.range (Q1 - b + 1),
      ((-1 : F) ^ k * ((Q1 - b).choose k : F)) * x ^ k := by
    intro x
    rw [sub_eq_add_neg, add_comm, add_pow]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [one_pow, mul_one, neg_eq_neg_one_mul, mul_pow]; ring
  simp_rw [h1, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hterm : ∀ k ∈ Finset.range (Q1 - b + 1),
      (∑ x : F, x ^ (Q1 - a) * (((-1 : F) ^ k * ((Q1 - b).choose k : F)) * x ^ k)) =
      if k = a then -((-1 : F) ^ a * ((Q1 - b).choose a : F)) else 0 := by
    intro k hk
    rw [Finset.mem_range] at hk
    have hre : ∀ x : F, x ^ (Q1 - a) * (((-1 : F) ^ k * ((Q1 - b).choose k : F)) * x ^ k) =
        ((-1 : F) ^ k * ((Q1 - b).choose k : F)) * x ^ (Q1 - a + k) := fun x => by
      rw [pow_add]; ring
    simp_rw [hre, ← Finset.mul_sum]
    have hpos : 0 < Q1 - a + k := by omega
    rw [sum_pow_finiteField hpos]
    have hdvd_iff : Q1 ∣ Q1 - a + k ↔ k = a := by
      constructor
      · rintro ⟨t, ht⟩
        have hlt1 : 0 < Q1 - a + k := by omega
        have hlt2 : Q1 - a + k < 2 * Q1 := by omega
        have ht1 : t = 1 := by nlinarith
        subst ht1; omega
      · rintro rfl; exact ⟨1, by omega⟩
    split_ifs with h1 h2 h2
    · subst h2; ring
    · exact absurd (hdvd_iff.mp h1) h2
    · exact absurd (hdvd_iff.mpr h2) h1
    · ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  have ha_mem : a ∈ Finset.range (Q1 - b + 1) := Finset.mem_range.mpr (by omega)
  simp [ha_mem]

/-- Valuation of an element of a Dedekind domain at a nonzero prime ideal `P`. -/
noncomputable def pval {R : Type*} [CommRing R] [IsDedekindDomain R]
    (P : Ideal R) (x : R) : ℕ :=
  (normalizedFactors (Ideal.span {x})).count P

section PVal
variable {R : Type*} [CommRing R] [IsDedekindDomain R]

lemma pval_one (P : Ideal R) : pval P 1 = 0 := by
  unfold pval
  rw [Ideal.span_singleton_one, ← Ideal.one_eq_top, normalizedFactors_one]
  simp

lemma pval_mul {P : Ideal R} {x y : R} (hx : x ≠ 0) (hy : y ≠ 0) :
    pval P (x * y) = pval P x + pval P y := by
  unfold pval
  have h1 : Ideal.span {x} ≠ 0 := mt Ideal.span_singleton_eq_bot.mp hx
  have h2 : Ideal.span {y} ≠ 0 := mt Ideal.span_singleton_eq_bot.mp hy
  rw [← Ideal.span_singleton_mul_span_singleton,
    normalizedFactors_mul h1 h2, Multiset.count_add]

lemma pval_pow {P : Ideal R} {x : R} (hx : x ≠ 0) (n : ℕ) :
    pval P (x ^ n) = n * pval P x := by
  induction n with
  | zero => rw [pow_zero, pval_one, zero_mul]
  | succ n ih => rw [pow_succ, pval_mul (pow_ne_zero n hx) hx, ih, add_mul, one_mul]

lemma pval_eq_zero_of_not_mem {P : Ideal R} {x : R} (hx : x ∉ P) :
    pval P x = 0 := by
  unfold pval
  rw [Multiset.count_eq_zero]
  intro hmem
  have hdvd : P ∣ Ideal.span {x} := dvd_of_mem_normalizedFactors hmem
  have hle : Ideal.span {x} ≤ P := Ideal.le_of_dvd hdvd
  exact hx (hle (Ideal.subset_span rfl))

lemma pval_le_of_dvd {P : Ideal R} {x y : R} (hy : y ≠ 0) (h : x ∣ y) :
    pval P x ≤ pval P y := by
  obtain ⟨z, rfl⟩ := h
  have hx : x ≠ 0 := left_ne_zero_of_mul hy
  have hz : z ≠ 0 := right_ne_zero_of_mul hy
  rw [pval_mul hx hz]; omega

lemma pval_eq_zero_of_isUnit {P : Ideal R} (hP : P.IsPrime) {u : R} (hu : IsUnit u) :
    pval P u = 0 :=
  pval_eq_zero_of_not_mem (fun h => hP.ne_top (Ideal.eq_top_of_isUnit_mem P h hu))

lemma pval_prod {ι : Type*} {P : Ideal R} {s : Finset ι} {f : ι → R}
    (hf : ∀ i ∈ s, f i ≠ 0) :
    pval P (∏ i ∈ s, f i) = ∑ i ∈ s, pval P (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [pval_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      pval_mul (hf a (Finset.mem_insert_self a s))
        (Finset.prod_ne_zero_iff.mpr fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

end PVal

/-- Construct a primitive additive character on a finite field `F` of card `q^f` into `R`
    containing a primitive `q`-th root of unity `ζq`, invariant under Frobenius `x ↦ x^q`,
    and taking values in powers of `ζq`. -/
lemma exists_frob_addChar {q f : ℕ} [hq : Fact q.Prime] (hf : 0 < f)
    {F : Type*} [Field F] [Fintype F] [CharP F q] (hcard : Fintype.card F = q ^ f)
    {R : Type*} [CommRing R] [IsDomain R] {ζq : R} (hζq : IsPrimitiveRoot ζq q) :
    ∃ ψ : AddChar F R, ψ.IsPrimitive ∧ (∀ x : F, ψ (x ^ q) = ψ x) ∧
      (∀ x : F, ∃ k : ℕ, ψ x = ζq ^ k) := by
  classical
  let castF : ZMod q →+* F := ZMod.castHom (dvd_refl q) F
  let tr : F → F := fun x => ∑ i ∈ Finset.range f, x ^ (q ^ i)
  have htr_add : ∀ x y : F, tr (x + y) = tr x + tr y := by
    intro x y
    simp only [tr, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hpow : ∀ (m : ℕ) (z : F), z ^ (q ^ m) = ((frobenius F q)^[m]) z := by
      intro m z
      induction m with
      | zero => simp
      | succ k ih => rw [Function.iterate_succ_apply', ← ih, frobenius_def, ← pow_mul, ← pow_succ]
    have hadd_iter : ∀ (m : ℕ), ((frobenius F q)^[m]) (x + y) =
        ((frobenius F q)^[m]) x + ((frobenius F q)^[m]) y := by
      intro m
      induction m with
      | zero => simp
      | succ k ih => simp only [Function.iterate_succ_apply', ih, map_add]
    rw [hpow, hpow, hpow, hadd_iter]
  have htr_frob : ∀ x : F, tr (x ^ q) = tr x := by
    intro x
    simp only [tr]
    have hpow : ∀ i, (x ^ q) ^ (q ^ i) = x ^ (q ^ (i + 1)) := fun i => by
      rw [← pow_mul, ← pow_succ']
    simp_rw [hpow]
    have hxf : x ^ (q ^ f) = x := by
      rw [← hcard]; exact FiniteField.pow_card x
    cases f with
    | zero => omega
    | succ k =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ', hxf, pow_zero, pow_one]
  have htr_pow_q : ∀ x : F, (tr x) ^ q = tr x := by
    intro x
    have h1 : (tr x) ^ q = tr (x ^ q) := by
      simp only [tr]
      rw [← frobenius_def, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [frobenius_def, ← pow_mul, mul_comm, pow_mul]
    rw [h1, htr_frob]
  have htr_mem : ∀ x : F, ∃ c : ZMod q, castF c = tr x := by
    intro x
    let poly : F[X] := X ^ q - X
    have hdeg : poly.natDegree = q := by
      have hlt : (X : F[X]).degree < (X ^ q : F[X]).degree := by
        rw [degree_X, degree_X_pow]; exact_mod_cast hq.out.one_lt
      rw [natDegree_sub_eq_left_of_natDegree_lt (by rw [natDegree_X, natDegree_X_pow]; exact hq.out.one_lt),
        natDegree_X_pow]
    have hne0 : poly ≠ 0 := by
      intro h; rw [h, natDegree_zero] at hdeg; exact hq.out.ne_zero hdeg.symm
    let S : Finset F := Finset.univ.image castF
    have hinj : Function.Injective castF := castF.injective
    have hScard : S.card = q := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, ZMod.card]
    have hSsub : S ⊆ poly.roots.toFinset := by
      intro y hy
      rw [Multiset.mem_toFinset, mem_roots hne0, IsRoot.def, eval_sub, eval_pow, eval_X]
      obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hy
      rw [← map_pow, ZMod.pow_card, sub_self]
    have hcard_le : poly.roots.toFinset.card ≤ q :=
      (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' poly).trans (by rw [hdeg]))
    have hSeq : S = poly.roots.toFinset := Finset.eq_of_subset_of_card_le hSsub (by omega)
    have hx_root : tr x ∈ poly.roots.toFinset := by
      rw [Multiset.mem_toFinset, mem_roots hne0, IsRoot.def, eval_sub, eval_pow, eval_X,
        htr_pow_q, sub_self]
    rw [← hSeq] at hx_root
    obtain ⟨c, _, hc⟩ := Finset.mem_image.mp hx_root
    exact ⟨c, hc⟩
  let trZ : F → ZMod q := fun x => (htr_mem x).choose
  have htrZ_spec : ∀ x : F, castF (trZ x) = tr x := fun x => (htr_mem x).choose_spec
  have htrZ_add : ∀ x y : F, trZ (x + y) = trZ x + trZ y := fun x y =>
    castF.injective (by simp only [map_add, htrZ_spec, htr_add])
  have htrZ_frob : ∀ x : F, trZ (x ^ q) = trZ x := fun x =>
    castF.injective (by simp only [htrZ_spec, htr_frob])
  have htr_ne_zero : ∃ x : F, trZ x ≠ 0 := by
    let P : F[X] := ∑ i ∈ Finset.range f, X ^ (q ^ i)
    have hPne : P ≠ 0 := by
      intro h0
      have hc := congrArg (fun p => p.coeff 1) h0
      simp only [P, finsetSum_coeff, coeff_X_pow, coeff_zero] at hc
      have h1 : (∑ i ∈ Finset.range f, if 1 = q ^ i then (1 : F) else 0) = 1 := by
        rw [Finset.sum_eq_single 0]
        · simp
        · intro i _ hi
          have : q ^ i ≠ 1 := by
            have := Nat.one_lt_pow hi hq.out.one_lt; omega
          simp [this.symm]
        · intro h; exact absurd (Finset.mem_range.mpr hf) h
      rw [h1] at hc
      exact one_ne_zero hc
    have hPdeg : P.natDegree ≤ q ^ (f - 1) := by
      refine (natDegree_sum_le _ _).trans ?_
      rw [Finset.fold_max_le]
      refine ⟨Nat.zero_le _, fun i hi => ?_⟩
      rw [Finset.mem_range] at hi
      simp only [Function.comp_apply, natDegree_X_pow]
      exact Nat.pow_le_pow_right hq.out.pos (by omega)
    have hlt : P.roots.toFinset.card < Fintype.card F := by
      have h1 : P.roots.toFinset.card ≤ q ^ (f - 1) :=
        (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' P).trans hPdeg)
      have h2 : q ^ (f - 1) < q ^ f := Nat.pow_lt_pow_right hq.out.one_lt (by omega)
      omega
    have hsub : ∃ x : F, x ∉ P.roots.toFinset := by
      by_contra h; push Not at h
      have : Finset.univ ⊆ P.roots.toFinset := fun x _ => h x
      have := Finset.card_le_card this
      rw [Finset.card_univ] at this; omega
    obtain ⟨x, hx⟩ := hsub
    refine ⟨x, fun h0 => hx ?_⟩
    rw [Multiset.mem_toFinset, mem_roots hPne, IsRoot.def]
    have hev : P.eval x = tr x := by simp [P, tr, eval_finsetSum]
    rw [hev, ← htrZ_spec, h0, map_zero]
  have hpow_mod : ∀ a b : ℕ, a % q = b % q → ζq ^ a = ζq ^ b := by
    intro a b hab
    have h1 : ζq ^ a = ζq ^ (a % q) := by
      conv_lhs => rw [← Nat.div_add_mod a q]
      rw [pow_add, pow_mul, hζq.pow_eq_one, one_pow, one_mul]
    have h2 : ζq ^ b = ζq ^ (b % q) := by
      conv_lhs => rw [← Nat.div_add_mod b q]
      rw [pow_add, pow_mul, hζq.pow_eq_one, one_pow, one_mul]
    rw [h1, h2, hab]
  let ψ : AddChar F R :=
    { toFun := fun x => ζq ^ (trZ x).val
      map_zero_eq_one' := by
        have h0 : trZ 0 = 0 := castF.injective (by rw [htrZ_spec]; simp [tr, zero_pow (pow_ne_zero _ hq.out.ne_zero)])
        rw [h0, ZMod.val_zero, pow_zero]
      map_add_eq_mul' := fun x y => by
        rw [htrZ_add, ← pow_add]
        exact hpow_mod _ _ (by rw [ZMod.val_add, Nat.mod_mod]) }
  refine ⟨ψ, ?_, fun x => ?_, fun x => ⟨(trZ x).val, rfl⟩⟩
  · intro a ha h1
    obtain ⟨x, hx⟩ := htr_ne_zero
    have hval := DFunLike.congr_fun h1 (a⁻¹ * x)
    simp only [AddChar.mulShift_apply, AddChar.one_apply, mul_inv_cancel_left₀ ha] at hval
    have hq_dvd : q ∣ (trZ x).val := hζq.dvd_of_pow_eq_one _ hval
    have hlt : (trZ x).val < q := ZMod.val_lt _
    have hz : (trZ x).val = 0 := Nat.eq_zero_of_dvd_of_lt hq_dvd hlt
    exact hx ((ZMod.val_eq_zero _).mp hz)
  · change ζq ^ (trZ (x ^ q)).val = ζq ^ (trZ x).val
    rw [htrZ_frob]

/-- Main Gauss sum valuation theorem: `pval P (gaussSum (ω^(q^f - 1 - n)) ψ) = pval P (1 - ζq) * digitSum q n`. -/
theorem pval_gaussSum_eq {q f : ℕ} [hq : Fact q.Prime] (hf : 0 < f)
    {F : Type*} [Field F] [Fintype F] [CharP F q] (hcard : Fintype.card F = q ^ f)
    {R : Type*} [CommRing R] [CharZero R] [IsDedekindDomain R]
    {P : Ideal R} [hPm : P.IsMaximal]
    (ι : F →+* R ⧸ P)
    {ω : MulChar F R} (hω : ∀ x : F, Ideal.Quotient.mk P (ω x) = ι x)
    {ζq : R} (hζq : IsPrimitiveRoot ζq q)
    {ψ : AddChar F R} (hψ : ψ.IsPrimitive) (hψf : ∀ x : F, ψ (x ^ q) = ψ x)
    (hψpow : ∀ x : F, ∃ k : ℕ, ψ x = ζq ^ k) :
    ∀ n : ℕ, 0 < n → n < q ^ f - 1 →
      pval P (gaussSum (ω ^ (q ^ f - 1 - n)) ψ) = pval P (1 - ζq) * digitSum q n := by
  classical
  let _ : Field (R ⧸ P) := Ideal.Quotient.field P
  have hPprime : P.IsPrime := hPm.isPrime
  have hq1 : 1 < q := hq.out.one_lt
  have hqf1 : 1 < q ^ f := one_lt_pow₀ hq1 hf.ne'
  have hq_ne : (q : R) ≠ 0 := Nat.cast_ne_zero.mpr hq.out.ne_zero
  have hcard_ne : (Fintype.card F : R) ≠ 0 := by
    rw [hcard, Nat.cast_pow]; exact pow_ne_zero f hq_ne
  -- Step 1: pval P (q : R) = (q - 1) * pval P (1 - ζq)
  have hq_prod : (q : R) = ∏ z ∈ primitiveRoots q R, (1 - z) := by
    have hpoly := Polynomial.cyclotomic_eq_prod_X_sub_primitiveRoots hζq
    have hev := congrArg (Polynomial.eval 1) hpoly
    simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      Polynomial.eval_one_cyclotomic_prime] at hev
    exact hev
  have hdvd_sub : ∀ z ∈ primitiveRoots q R, pval P (1 - z) = pval P (1 - ζq) := by
    intro z hz
    have hz_prim : IsPrimitiveRoot z q := (mem_primitiveRoots hq.out.pos).mp hz
    obtain ⟨j, hj_lt, rfl⟩ := hζq.eq_pow_of_pow_eq_one hz_prim.pow_eq_one
    have hj_pos : 0 < j := by
      by_contra h0; push Not at h0
      have hj0 : j = 0 := by omega
      subst hj0; rw [pow_zero] at hz_prim; exact hz_prim.ne_one hq1 rfl
    have hne1 : (1 - ζq : R) ≠ 0 := sub_ne_zero.mpr (hζq.ne_one hq1).symm
    have hnej : (1 - ζq ^ j : R) ≠ 0 := sub_ne_zero.mpr (hz_prim.ne_one hq1).symm
    have h1 : (1 - ζq) ∣ (1 - ζq ^ j) := by
      refine ⟨∑ k ∈ Finset.range j, ζq ^ k, ?_⟩
      rw [mul_comm, geom_sum_mul_neg]
    have ⟨k, hk⟩ : ∃ k, (j * k) % q = 1 := ⟨(j : ZMod q)⁻¹.val, by
      have hju : (j : ZMod q) ≠ 0 := by
        rw [Ne, ZMod.natCast_eq_zero_iff]; exact Nat.not_dvd_of_pos_of_lt hj_pos hj_lt
      have hmul := mul_inv_cancel₀ hju
      have hv := congrArg ZMod.val hmul
      rw [ZMod.val_mul, ZMod.val_one, ZMod.val_natCast, Nat.mod_mul_mod] at hv
      exact hv⟩
    have h2 : (1 - ζq ^ j) ∣ (1 - ζq) := by
      have hpow : (ζq ^ j) ^ k = ζq := by
        rw [← pow_mul, ← Nat.div_add_mod (j * k) q, pow_add, pow_mul, hζq.pow_eq_one,
          one_pow, one_mul, hk, pow_one]
      conv_rhs => rw [← hpow]
      refine ⟨∑ i ∈ Finset.range k, (ζq ^ j) ^ i, ?_⟩
      rw [mul_comm, geom_sum_mul_neg]
    exact le_antisymm (pval_le_of_dvd hne1 h2) (pval_le_of_dvd hnej h1)
  have hval_q : pval P (q : R) = (q - 1) * pval P (1 - ζq) := by
    rw [hq_prod, pval_prod]
    · rw [Finset.sum_congr rfl hdvd_sub, Finset.sum_const, hζq.card_primitiveRoots,
        Nat.totient_prime hq.out, smul_eq_mul]
    · intro z hz
      exact sub_ne_zero.mpr (((mem_primitiveRoots hq.out.pos).mp hz).ne_one hq1).symm
  -- Step 2: nontriviality of ω^k for 0 < k < q^f - 1
  have hω_ne_one : ∀ k : ℕ, 0 < k → k < q ^ f - 1 → ω ^ k ≠ 1 := by
    intro k hk0 hklt h1
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
    have hgk : (g : F) ^ k ≠ 1 := by
      intro h
      have hord : orderOf g = q ^ f - 1 := by
        rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, Fintype.card_units, hcard]
      have hd : orderOf g ∣ k := orderOf_dvd_iff_pow_eq_one.mpr (by ext; simpa using h)
      have := Nat.le_of_dvd hk0 hd; omega
    have hval := congrArg (Ideal.Quotient.mk P) (DFunLike.congr_fun h1 (g : F))
    rw [MulChar.pow_apply' _ hk0.ne', map_pow, hω, ← map_pow, MulChar.one_apply g.isUnit, map_one] at hval
    exact hgk (ι.injective (hval.trans (map_one ι).symm))
  have hω_unit_pow : ∀ u : Fˣ, ω (u : F) ^ (q ^ f - 1) = 1 := by
    intro u
    rw [← map_pow, ← hcard, ← Fintype.card_units]
    have : (u : F) ^ Fintype.card Fˣ = 1 := by
      rw [← Units.val_pow_eq_pow_val, pow_card_eq_one, Units.val_one]
    rw [this, map_one]
  have hω_pow_one : ω ^ (q ^ f - 1) = 1 := by
    ext u
    rw [MulChar.pow_apply' _ (by omega), MulChar.one_apply u.isUnit]
    exact hω_unit_pow u
  intro n0 hn0_pos hn0_lt
  have hqf2 : 2 < q ^ f := by omega
  -- Step 3: pval P (gaussSum (ω^(q^f - 1 - q^j)) ψ) ≥ pval P (1 - ζq)
  have h_base : ∀ j : ℕ, j < f → pval P (1 - ζq) ≤ pval P (gaussSum (ω ^ (q ^ f - 1 - q ^ j)) ψ) := by
    intro j hj
    have hqj_lt : q ^ j < q ^ f := Nat.pow_lt_pow_right hq1 hj
    have hqj_le : q ^ j ≤ q ^ f - 1 := by omega
    have hgs_eq : gaussSum (ω ^ (q ^ f - 1 - q ^ j)) ψ = gaussSum (ω ^ (q ^ f - 2)) ψ := by
      have hfrob_bij : ∀ m : ℕ, Function.Bijective (fun x : F => x ^ (q ^ m)) := by
        intro m
        have hcomp : (fun x : F => x ^ (q ^ m)) = (frobenius F q)^[m] := by
          ext x
          induction m with
          | zero => simp
          | succ k ih => rw [Function.iterate_succ_apply', ← ih, frobenius_def, ← pow_mul, ← pow_succ]
        rw [hcomp]
        exact (Finite.injective_iff_bijective.mp (frobenius_inj F q)).iterate m
      have hψ_iter : ∀ (m : ℕ) (x : F), ψ (x ^ (q ^ m)) = ψ x := by
        intro m x
        induction m with
        | zero => simp
        | succ k ih => rw [pow_succ, pow_mul, hψf, ih]
      unfold gaussSum
      refine Fintype.sum_bijective (fun x : F => x ^ (q ^ j)) (hfrob_bij j) _ _ fun x => ?_
      rw [hψ_iter]
      congr 1
      by_cases hx : x = 0
      · subst hx
        rw [zero_pow (pow_ne_zero j hq.out.ne_zero)]
        simp [MulChar.map_zero]
      · let u : Fˣ := Units.mk0 x hx
        have hxu : IsUnit x := u.isUnit
        have hωpow : ω x ^ (q ^ f - 1) = 1 := hω_unit_pow u
        have h1 : (ω ^ (q ^ f - 1 - q ^ j)) x = ω x ^ (q ^ f - 1 - q ^ j) := by
          by_cases hsub : q ^ f - 1 - q ^ j = 0
          · rw [hsub, pow_zero, pow_zero, MulChar.one_apply hxu]
          · exact MulChar.pow_apply' _ hsub x
        have h2 : (ω ^ (q ^ f - 2)) (x ^ (q ^ j)) = ω x ^ (q ^ j * (q ^ f - 2)) := by
          rw [MulChar.pow_apply' _ (by omega), map_pow, ← pow_mul, mul_comm]
        rw [h1, h2]
        have hmul : ω x ^ (q ^ f - 1 - q ^ j) * ω x ^ (q ^ j) = 1 := by
          rw [← pow_add, Nat.sub_add_cancel hqj_le, hωpow]
        have hmul2 : ω x ^ (q ^ j * (q ^ f - 2)) * ω x ^ (q ^ j) = 1 := by
          rw [← pow_add, show q ^ j * (q ^ f - 2) + q ^ j = (q ^ f - 1) * q ^ j by
            have hge2 : 2 ≤ q ^ f := by omega
            zify [hge2, hqf1.le]; ring]
          rw [pow_mul, hωpow, one_pow]
        have hnz : ω x ^ (q ^ j) ≠ 0 := by
          intro h0
          rw [h0, mul_zero] at hmul; exact zero_ne_one hmul
        exact mul_right_cancel₀ hnz (hmul.trans hmul2.symm)
    rw [hgs_eq]
    have hne : ω ^ (q ^ f - 2) ≠ 1 := hω_ne_one (q ^ f - 2) (by omega) (by omega)
    have hsum0 : ∑ x : F, (ω ^ (q ^ f - 2)) x = 0 := MulChar.sum_eq_zero_of_ne_one hne
    have hdvd : (1 - ζq) ∣ gaussSum (ω ^ (q ^ f - 2)) ψ := by
      have hrew : gaussSum (ω ^ (q ^ f - 2)) ψ = ∑ x : F, (ω ^ (q ^ f - 2)) x * (ψ x - 1) := by
        unfold gaussSum
        simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, hsum0, sub_zero]
      rw [hrew]
      refine Finset.dvd_sum fun x _ => dvd_mul_of_dvd_right ?_ _
      obtain ⟨k, hk⟩ := hψpow x
      rw [hk]
      refine ⟨-(∑ i ∈ Finset.range k, ζq ^ i), ?_⟩
      rw [mul_neg, mul_comm, geom_sum_mul_neg]; ring
    have hgs_ne : gaussSum (ω ^ (q ^ f - 2)) ψ ≠ 0 :=
      gaussSum_ne_zero_of_nontrivial hcard_ne hne hψ
    exact pval_le_of_dvd hgs_ne hdvd
  -- Step 4: Lower bound by induction on digitSum q n
  have h_lower : ∀ s : ℕ, ∀ n : ℕ, 0 < n → n < q ^ f - 1 → digitSum q n = s →
      pval P (1 - ζq) * s ≤ pval P (gaussSum (ω ^ (q ^ f - 1 - n)) ψ) := by
    intro s
    induction s with
    | zero =>
      intro n hn0 _ hds
      exfalso; have := (digitSum_pos_iff q hq1 n).mpr hn0; omega
    | succ s ih =>
      intro n hn0 hnlt hds
      obtain ⟨j, hj⟩ := exists_digit_pos q hq1 hn0
      obtain ⟨hle, hds_sub, hdig⟩ := digitSum_sub_pow q hq1 n j hj
      have hj_lt : j < f := by
        by_contra hge; push Not at hge
        have : q ^ f ≤ q ^ j := Nat.pow_le_pow_right hq.out.pos hge
        omega
      by_cases hs0 : s = 0
      · subst hs0
        have ha0 : n - q ^ j = 0 := by
          by_contra hne
          have := (digitSum_pos_iff q hq1 (n - q ^ j)).mpr (Nat.pos_of_ne_zero hne)
          omega
        have hneq : n = q ^ j := by omega
        subst hneq
        simpa using h_base j hj_lt
      · set a := n - q ^ j
        have ha0 : 0 < a := by
          by_contra h0; push Not at h0
          have : a = 0 := by omega
          rw [this, digitSum_zero] at hds_sub; omega
        have ha_lt : a < q ^ f - 1 := by omega
        have hqj_lt : q ^ j < q ^ f - 1 := by omega
        have h_iha := ih a ha0 ha_lt (by omega)
        have h_ihj := h_base j hj_lt
        have hmul_char : ω ^ (q ^ f - 1 - a) * ω ^ (q ^ f - 1 - q ^ j) = ω ^ (q ^ f - 1 - n) := by
          rw [← pow_add, show (q ^ f - 1 - a) + (q ^ f - 1 - q ^ j) = (q ^ f - 1) + (q ^ f - 1 - n) by omega,
            pow_add, hω_pow_one, one_mul]
        have hne_prod : ω ^ (q ^ f - 1 - a) * ω ^ (q ^ f - 1 - q ^ j) ≠ 1 := by
          rw [hmul_char]; exact hω_ne_one (q ^ f - 1 - n) (by omega) (by omega)
        have hjac_eq := jacobiSum_mul_nontrivial hne_prod ψ
        rw [hmul_char] at hjac_eq
        have hjac_not_mem : jacobiSum (ω ^ (q ^ f - 1 - a)) (ω ^ (q ^ f - 1 - q ^ j)) ∉ P := by
          intro hmem
          have hmk0 : Ideal.Quotient.mk P (jacobiSum (ω ^ (q ^ f - 1 - a)) (ω ^ (q ^ f - 1 - q ^ j))) = 0 :=
            Ideal.Quotient.eq_zero_iff_mem.mpr hmem
          have hmk : Ideal.Quotient.mk P (jacobiSum (ω ^ (q ^ f - 1 - a)) (ω ^ (q ^ f - 1 - q ^ j))) =
              ι (∑ x : F, x ^ (Fintype.card F - 1 - a) * (1 - x) ^ (Fintype.card F - 1 - q ^ j)) := by
            unfold jacobiSum
            rw [map_sum, map_sum]
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [map_mul, map_mul, hcard]
            congr 1
            · rw [MulChar.pow_apply' _ (show q ^ f - 1 - a ≠ 0 by omega), map_pow, hω, map_pow]
            · rw [MulChar.pow_apply' _ (show q ^ f - 1 - q ^ j ≠ 0 by omega), map_pow, hω, map_pow]
          rw [hmk, sum_pow_mul_one_sub_pow ha0 (pow_pos hq.out.pos j) (by rw [hcard]; omega)] at hmk0
          have hF0 : -((-1 : F) ^ a * ((Fintype.card F - 1 - q ^ j).choose a : F)) = 0 :=
            ι.injective (hmk0.trans (map_zero ι).symm)
          rw [neg_eq_zero, mul_eq_zero] at hF0
          have hch0 : ((q ^ f - 1 - q ^ j).choose a : F) = 0 := by
            rw [hcard] at hF0
            exact hF0.resolve_left (pow_ne_zero a (neg_ne_zero.mpr one_ne_zero))
          have hqdvd : q ∣ (q ^ f - 1 - q ^ j).choose a := (CharP.cast_eq_zero_iff F q _).mp hch0
          apply not_dvd_choose_of_digits_le q a (q ^ f - 1 - q ^ j) ?_ hqdvd
          intro i
          have hdig_qf1 : ∀ k, ((q ^ f - 1) / q ^ k) % q = if k < f then q - 1 else 0 := by
            intro k
            by_cases hk : k < f
            · rw [if_pos hk]
              have hdiv : (q ^ f - 1) / q ^ k = q ^ (f - k) - 1 := by
                have hmul : q ^ f = q ^ k * q ^ (f - k) := by rw [← pow_add, Nat.add_sub_of_le hk.le]
                have h1 : 1 ≤ q ^ (f - k) := Nat.one_le_pow _ _ hq.out.pos
                have h2 : 1 ≤ q ^ k := Nat.one_le_pow _ _ hq.out.pos
                have hsub : q ^ f - 1 = q ^ k * (q ^ (f - k) - 1) + (q ^ k - 1) := by
                  have hdist : q ^ k * (q ^ (f - k) - 1) + q ^ k = q ^ f := by
                    rw [← Nat.mul_add_one, Nat.sub_add_cancel h1, ← hmul]
                  omega
                rw [hsub, Nat.mul_add_div (pow_pos hq.out.pos k), Nat.div_eq_of_lt (by omega), add_zero]
              rw [hdiv]
              have hfk : 1 ≤ f - k := by omega
              have hmul : q ^ (f - k) = q * q ^ (f - k - 1) := by
                rw [← pow_succ', Nat.sub_add_cancel hfk]
              have h1 : 1 ≤ q ^ (f - k - 1) := Nat.one_le_pow _ _ hq.out.pos
              have hsub : q ^ (f - k) - 1 = q * (q ^ (f - k - 1) - 1) + (q - 1) := by
                have hdist : q * (q ^ (f - k - 1) - 1) + q = q ^ (f - k) := by
                  rw [← Nat.mul_add_one, Nat.sub_add_cancel h1, ← hmul]
                omega
              rw [hsub, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
            · rw [if_neg hk]
              have : q ^ f ≤ q ^ k := Nat.pow_le_pow_right hq.out.pos (by omega)
              rw [Nat.div_eq_of_lt (by omega), Nat.zero_mod]
          have hpos_j : 0 < ((q ^ f - 1) / q ^ j) % q := by rw [hdig_qf1 j, if_pos hj_lt]; omega
          have hdig_N := (digitSum_sub_pow q hq1 (q ^ f - 1) j hpos_j).2.2 i
          rw [hdig_N, hdig_qf1 j, if_pos hj_lt, hdig_qf1 i, hdig i]
          split_ifs with hij hif
          · have : (n / q ^ j) % q < q := Nat.mod_lt _ hq.out.pos; omega
          · have : (n / q ^ i) % q < q := Nat.mod_lt _ hq.out.pos; omega
          · have hge : q ^ f ≤ q ^ i := Nat.pow_le_pow_right hq.out.pos (by omega)
            rw [Nat.div_eq_of_lt (by omega), Nat.zero_mod]
        have hgs_n_ne : gaussSum (ω ^ (q ^ f - 1 - n)) ψ ≠ 0 :=
          gaussSum_ne_zero_of_nontrivial hcard_ne
            (hω_ne_one (q ^ f - 1 - n) (by omega) (by omega)) hψ
        have hgs_a_ne : gaussSum (ω ^ (q ^ f - 1 - a)) ψ ≠ 0 :=
          gaussSum_ne_zero_of_nontrivial hcard_ne
            (hω_ne_one (q ^ f - 1 - a) (by omega) (by omega)) hψ
        have hgs_j_ne : gaussSum (ω ^ (q ^ f - 1 - q ^ j)) ψ ≠ 0 :=
          gaussSum_ne_zero_of_nontrivial hcard_ne
            (hω_ne_one (q ^ f - 1 - q ^ j) (by omega) (by have := pow_pos hq.out.pos j; omega)) hψ
        have hjac_ne : jacobiSum (ω ^ (q ^ f - 1 - a)) (ω ^ (q ^ f - 1 - q ^ j)) ≠ 0 :=
          fun h0 => hjac_not_mem (h0 ▸ P.zero_mem)
        have hvp := congrArg (pval P) hjac_eq
        rw [pval_mul hgs_n_ne hjac_ne, pval_mul hgs_a_ne hgs_j_ne,
          pval_eq_zero_of_not_mem hjac_not_mem, add_zero] at hvp
        have : pval P (1 - ζq) * (s + 1) = pval P (1 - ζq) * s + pval P (1 - ζq) := by ring
        omega
  -- Step 5: Exact equality using gaussSum_mul_gaussSum_eq_card!
  have h1 := h_lower (digitSum q n0) n0 hn0_pos hn0_lt rfl
  have h2 := h_lower (digitSum q (q ^ f - 1 - n0)) (q ^ f - 1 - n0) (by omega) (by omega) rfl
  have hinv_char : (ω ^ (q ^ f - 1 - n0))⁻¹ = ω ^ n0 := by
    rw [inv_eq_iff_mul_eq_one, ← pow_add, Nat.sub_add_cancel (by omega : n0 ≤ q ^ f - 1), hω_pow_one]
  have hprod := gaussSum_mul_gaussSum_eq_card (hω_ne_one (q ^ f - 1 - n0) (by omega) (by omega)) hψ
  rw [hinv_char, hcard, Nat.cast_pow] at hprod
  have hshift := mul_gaussSum_inv_eq_gaussSum (ω ^ n0) ψ
  have hu : IsUnit ((ω ^ n0) (-1 : F)) := by
    have : ((-1 : F) : F) = ((-1 : Fˣ) : F) := rfl
    rw [this]; exact (Units.isUnit (-1 : Fˣ)).map (ω ^ n0)
  have hgs1_ne : gaussSum (ω ^ (q ^ f - 1 - n0)) ψ ≠ 0 :=
    gaussSum_ne_zero_of_nontrivial hcard_ne
      (hω_ne_one (q ^ f - 1 - n0) (by omega) (by omega)) hψ
  have hgs2_ne : gaussSum (ω ^ n0) ψ⁻¹ ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hprod; exact (pow_ne_zero f hq_ne) hprod.symm
  have hval_eq : pval P (gaussSum (ω ^ n0) ψ⁻¹) = pval P (gaussSum (ω ^ n0) ψ) := by
    have := congrArg (pval P) hshift
    rw [pval_mul hu.ne_zero hgs2_ne, pval_eq_zero_of_isUnit hPprime hu, zero_add] at this
    exact this
  have hval_prod := congrArg (pval P) hprod
  rw [pval_mul hgs1_ne hgs2_ne, hval_eq, pval_pow hq_ne f, hval_q] at hval_prod
  have hsub_n : q ^ f - 1 - (q ^ f - 1 - n0) = n0 := by omega
  rw [hsub_n] at h2
  have hds := digitSum_sub_self q f hq1 n0 (by omega)
  have htot : pval P (1 - ζq) * digitSum q n0 + pval P (1 - ζq) * digitSum q (q ^ f - 1 - n0) =
      f * ((q - 1) * pval P (1 - ζq)) := by
    rw [← mul_add, hds]; ring
  omega

end GaussVal

/-! ### Part 3: Stickelberger's Theorem on `CyclotomicField p ℚ` and `regular_of_real_pid` -/

/-! ### Part 3: Stickelberger's Theorem on `CyclotomicField p ℚ` and `regular_of_real_pid` -/
section Stickelberger

open scoped NumberField Pointwise nonZeroDivisors

local instance (p : ℕ) [NeZero p] : IsCyclotomicExtension {p} ℚ (CyclotomicField p ℚ) :=
  CyclotomicField.isCyclotomicExtension p ℚ

lemma smul_ideal_eq_map {K : Type*} [Field K] [NumberField K] (σ : Gal(K/ℚ)) (I : Ideal (𝓞 K)) :
    σ • I = I.map (RingOfIntegers.mapRingEquiv σ.toRingEquiv).toRingHom := rfl

lemma pval_map_eq_ramIdx_mul {R S : Type*} [CommRing R] [IsDedekindDomain R]
    [CommRing S] [IsDedekindDomain S]
    (f : R →+* S) (hf_inj : Function.Injective f)
    {q : Ideal R} [hqm : q.IsMaximal]
    {P : Ideal S} [hPm : P.IsMaximal] (hcomap : P.comap f = q) :
    ∀ x : R, x ≠ 0 →
      pval P (f x) = (normalizedFactors (q.map f)).count P * pval q x := by
  classical
  have hcount_prod : ∀ s : Multiset (Ideal R), (∀ a ∈ s, a ≠ ⊥) →
      (normalizedFactors (s.prod.map f)).count P =
      (s.map (fun a => (normalizedFactors (a.map f)).count P)).sum := by
    intro s
    induction s using Multiset.induction with
    | empty =>
      intro _
      rw [Multiset.prod_zero, Ideal.one_eq_top, Ideal.map_top, ← Ideal.one_eq_top,
        normalizedFactors_one, Multiset.count_zero, Multiset.map_zero, Multiset.sum_zero]
    | cons a s ih =>
      intro hs
      have ha0 : a ≠ ⊥ := hs a (Multiset.mem_cons_self a s)
      have hs0 : s.prod ≠ ⊥ := fun h0 =>
        hs ⊥ (Multiset.mem_cons_of_mem (Multiset.prod_eq_zero_iff.mp h0)) rfl
      have hmap_ne : ∀ I : Ideal R, I ≠ ⊥ → I.map f ≠ ⊥ := fun I hI hbot => by
        apply hI; rw [Submodule.eq_bot_iff]; intro r hr
        have hmem : f r ∈ (⊥ : Ideal S) := hbot ▸ Ideal.mem_map_of_mem f hr
        exact hf_inj ((Ideal.mem_bot.mp hmem).trans (map_zero f).symm)
      rw [Multiset.prod_cons, Ideal.map_mul,
        normalizedFactors_mul (hmap_ne a ha0) (hmap_ne _ hs0), Multiset.count_add,
        ih (fun b hb => hs b (Multiset.mem_cons_of_mem hb)), Multiset.map_cons, Multiset.sum_cons]
  intro x hx
  have hspan_ne : Ideal.span {x} ≠ 0 := mt Ideal.span_singleton_eq_bot.mp hx
  have heq_id : (normalizedFactors (Ideal.span {x})).prod = Ideal.span {x} :=
    associated_iff_eq.mp (prod_normalizedFactors hspan_ne)
  have hmem_ne : ∀ a ∈ normalizedFactors (Ideal.span {x}), a ≠ ⊥ :=
    fun a ha => (prime_of_normalized_factor a ha).ne_zero
  have hterm : ∀ a ∈ normalizedFactors (Ideal.span {x}),
      (normalizedFactors (a.map f)).count P =
      if a = q then (normalizedFactors (q.map f)).count P else 0 := by
    intro a ha
    split_ifs with haq
    · subst haq; rfl
    · rw [Multiset.count_eq_zero]; intro hPmem
      have ha_le : a ≤ q := by
        rw [← hcomap]; exact Ideal.map_le_iff_le_comap.mp (Ideal.le_of_dvd (dvd_of_mem_normalizedFactors hPmem))
      have ha_max : a.IsMaximal :=
        (Ideal.isPrime_of_prime (prime_of_normalized_factor a ha)).isMaximal (hmem_ne a ha)
      exact haq (ha_max.eq_of_le hqm.ne_top ha_le)
  have hsum_ite : ∀ (s : Multiset (Ideal R)) (c : ℕ),
      (s.map (fun a => if a = q then c else 0)).sum = c * s.count q := by
    intro s c
    induction s using Multiset.induction with
    | empty => simp
    | cons a s ih =>
      rw [Multiset.map_cons, Multiset.sum_cons, ih, Multiset.count_cons]
      by_cases h : a = q
      · subst h; simp; ring
      · simp [h, Ne.symm h]
  unfold pval
  have hspan_map : Ideal.span {f x} = (Ideal.span {x}).map f := by
    rw [Ideal.map_span, Set.image_singleton]
  calc (normalizedFactors (Ideal.span {f x})).count P
    _ = (normalizedFactors ((normalizedFactors (Ideal.span {x})).prod.map f)).count P := by
        rw [hspan_map, heq_id]
    _ = ((normalizedFactors (Ideal.span {x})).map (fun a => (normalizedFactors (a.map f)).count P)).sum :=
        hcount_prod _ hmem_ne
    _ = ((normalizedFactors (Ideal.span {x})).map
          (fun a => if a = q then (normalizedFactors (q.map f)).count P else 0)).sum := by
        rw [Multiset.map_congr rfl hterm]
    _ = (normalizedFactors (q.map f)).count P * (normalizedFactors (Ideal.span {x})).count q :=
        hsum_ite _ _

lemma count_normalizedFactors_map_ringEquiv {R : Type*} [CommRing R] [IsDedekindDomain R]
    (e : R ≃+* R) (I P : Ideal R) (hI : I ≠ ⊥) :
    (normalizedFactors (I.map e.toRingHom)).count (P.map e.toRingHom) =
      (normalizedFactors I).count P := by
  classical
  have hcomap : (P.map e.toRingHom).comap e.toRingHom = P := by
    ext x
    rw [Ideal.mem_comap, Ideal.mem_map_iff_of_surjective e.toRingHom e.surjective]
    exact ⟨fun ⟨y, hy, hxy⟩ => e.injective hxy ▸ hy, fun hx => ⟨x, hx, rfl⟩⟩
  by_cases hPp : P.IsPrime ∧ P ≠ ⊥
  · have hPmax : P.IsMaximal := hPp.1.isMaximal hPp.2
    have hPe_max : (P.map e.toRingHom).IsMaximal := Ideal.map_isMaximal_of_equiv e
    have hPe0 : P.map e.toRingHom ≠ ⊥ := fun hbot => hPp.2 (by rw [← hcomap, hbot]; ext x; simp)
    have hPe_irr : Irreducible (P.map e.toRingHom) :=
      (Ideal.prime_of_isPrime hPe0 hPe_max.isPrime).irreducible
    have hcount_self : (normalizedFactors (P.map e.toRingHom)).count (P.map e.toRingHom) = 1 := by
      rw [normalizedFactors_irreducible hPe_irr, normalize_eq, Multiset.count_singleton_self]
    have hfac := associated_iff_eq.mp (prod_normalizedFactors hI)
    have hmem_ne : ∀ a ∈ normalizedFactors I, a ≠ ⊥ :=
      fun a ha => (prime_of_normalized_factor a ha).ne_zero
    have hcount_prod : ∀ s : Multiset (Ideal R), (∀ a ∈ s, a ≠ ⊥) →
        (normalizedFactors (s.prod.map e.toRingHom)).count (P.map e.toRingHom) =
        (s.map (fun a => (normalizedFactors (a.map e.toRingHom)).count (P.map e.toRingHom))).sum := by
      intro s
      induction s using Multiset.induction with
      | empty =>
        intro _
        rw [Multiset.prod_zero, Ideal.one_eq_top, Ideal.map_top, ← Ideal.one_eq_top,
          normalizedFactors_one, Multiset.count_zero, Multiset.map_zero, Multiset.sum_zero]
      | cons a s ih =>
        intro hs
        have ha0 : a ≠ ⊥ := hs a (Multiset.mem_cons_self a s)
        have hs0 : s.prod ≠ ⊥ := fun h0 =>
          hs ⊥ (Multiset.mem_cons_of_mem (Multiset.prod_eq_zero_iff.mp h0)) rfl
        have hmap_ne : ∀ J : Ideal R, J ≠ ⊥ → J.map e.toRingHom ≠ ⊥ := fun J hJ hbot => by
          apply hJ; rw [Submodule.eq_bot_iff]; intro r hr
          have : e r ∈ (⊥ : Ideal R) := hbot ▸ Ideal.mem_map_of_mem _ hr
          exact e.injective ((Ideal.mem_bot.mp this).trans (map_zero e).symm)
        rw [Multiset.prod_cons, Ideal.map_mul,
          normalizedFactors_mul (hmap_ne a ha0) (hmap_ne _ hs0), Multiset.count_add,
          ih (fun b hb => hs b (Multiset.mem_cons_of_mem hb)), Multiset.map_cons, Multiset.sum_cons]
    have hterm : ∀ a ∈ normalizedFactors I,
        (normalizedFactors (a.map e.toRingHom)).count (P.map e.toRingHom) =
        if a = P then 1 else 0 := by
      intro a ha
      split_ifs with haP
      · subst haP; exact hcount_self
      · rw [Multiset.count_eq_zero]; intro hmem
        have ha_le : a ≤ P := by
          rw [← hcomap]; exact Ideal.map_le_iff_le_comap.mp (Ideal.le_of_dvd (dvd_of_mem_normalizedFactors hmem))
        have ha_max : a.IsMaximal :=
          (Ideal.isPrime_of_prime (prime_of_normalized_factor a ha)).isMaximal (hmem_ne a ha)
        exact haP (ha_max.eq_of_le hPmax.ne_top ha_le)
    have hsum_ite : ∀ (s : Multiset (Ideal R)),
        (s.map (fun a => if a = P then 1 else 0)).sum = s.count P := by
      intro s
      induction s using Multiset.induction with
      | empty => simp
      | cons a s ih =>
        rw [Multiset.map_cons, Multiset.sum_cons, ih, Multiset.count_cons]
        by_cases h : a = P
        · subst h; simp; omega
        · simp [h, Ne.symm h]
    calc (normalizedFactors (I.map e.toRingHom)).count (P.map e.toRingHom)
      _ = (normalizedFactors ((normalizedFactors I).prod.map e.toRingHom)).count (P.map e.toRingHom) := by rw [hfac]
      _ = ((normalizedFactors I).map (fun a => (normalizedFactors (a.map e.toRingHom)).count (P.map e.toRingHom))).sum :=
          hcount_prod _ hmem_ne
      _ = ((normalizedFactors I).map (fun a => if a = P then 1 else 0)).sum := by
          rw [Multiset.map_congr rfl hterm]
      _ = (normalizedFactors I).count P := hsum_ite _
  · have h1 : (normalizedFactors I).count P = 0 := by
      rw [Multiset.count_eq_zero]; intro hm
      have hp := prime_of_normalized_factor P hm
      exact hPp ⟨Ideal.isPrime_of_prime hp, hp.ne_zero⟩
    have h2 : (normalizedFactors (I.map e.toRingHom)).count (P.map e.toRingHom) = 0 := by
      rw [Multiset.count_eq_zero]; intro hm
      have hp := prime_of_normalized_factor _ hm
      have : (P.map e.toRingHom).IsPrime := Ideal.isPrime_of_prime hp
      have hP_prime : P.IsPrime := hcomap ▸ Ideal.comap_isPrime e.toRingHom (P.map e.toRingHom)
      have hP_ne0 : P ≠ ⊥ := fun h0 => hp.ne_zero (by rw [h0, Ideal.map_bot]; rfl)
      exact hPp ⟨hP_prime, hP_ne0⟩
    rw [h1, h2]

lemma pval_map_ringEquiv {R : Type*} [CommRing R] [IsDedekindDomain R]
    (e : R ≃+* R) (P : Ideal R) {x : R} (hx : x ≠ 0) :
    pval (P.map e.symm.toRingHom) x = pval P (e x) := by
  unfold pval
  have h1 : Ideal.span {x} ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp hx
  have h := count_normalizedFactors_map_ringEquiv e (Ideal.span {x}) (P.map e.symm.toRingHom) h1
  rw [Ideal.map_span, Set.image_singleton, Ideal.map_map] at h
  have hcomp : e.toRingHom.comp e.symm.toRingHom = RingHom.id R := by ext y; simp
  rw [hcomp, Ideal.map_id] at h
  exact h.symm

lemma exists_isPrimitiveRoot_of_splits {L : Type*} [Field L] [CharZero L] {n : ℕ} (hn : 0 < n)
    (hsp : (X ^ n - 1 : L[X]).Splits) :
    ∃ ζ : L, IsPrimitiveRoot ζ n := by
  classical
  have hsep : (X ^ n - 1 : L[X]).Separable :=
    Polynomial.X_pow_sub_one_separable_iff.mpr (Nat.cast_ne_zero.mpr hn.ne')
  have hdeg : (X ^ n - 1 : L[X]).natDegree = n := Polynomial.natDegree_X_pow_sub_C
  have hcard : (X ^ n - 1 : L[X]).roots.card = n := by
    rw [← Polynomial.Splits.natDegree_eq_card_roots hsp, hdeg]
  have hnodup : (X ^ n - 1 : L[X]).roots.Nodup := Polynomial.nodup_roots hsep
  let S : Finset L := (X ^ n - 1 : L[X]).roots.toFinset
  have hScard : S.card = n := by
    rw [Multiset.toFinset_card_of_nodup hnodup, hcard]
  have hne0 : (X ^ n - 1 : L[X]) ≠ 0 := by
    intro h; rw [h, natDegree_zero] at hdeg; omega
  have hmem : ∀ z : L, z ∈ S ↔ z ^ n = 1 := fun z => by
    simp only [S, Multiset.mem_toFinset, mem_roots hne0, IsRoot.def, eval_sub, eval_pow, eval_X,
      eval_one, sub_eq_zero]
  let G : Subgroup Lˣ :=
    { carrier := { u : Lˣ | (u : L) ^ n = 1 }
      mul_mem' := fun {a b} ha hb => by
        show ((a * b : Lˣ) : L) ^ n = 1
        rw [Units.val_mul, mul_pow, ha, hb, mul_one]
      one_mem' := by show ((1 : Lˣ) : L) ^ n = 1; simp
      inv_mem' := fun {a} ha => by
        show ((a⁻¹ : Lˣ) : L) ^ n = 1
        rw [Units.val_inv_eq_inv_val, inv_pow, ha, inv_one] }
  let eGS : G ≃ S :=
    { toFun := fun u => ⟨(u.1 : L), (hmem _).mpr u.2⟩
      invFun := fun z =>
        have hzn : z.1 ^ n = 1 := (hmem z.1).mp z.2
        have hz0 : z.1 ≠ 0 := fun h0 => by rw [h0, zero_pow hn.ne'] at hzn; exact zero_ne_one hzn
        ⟨Units.mk0 z.1 hz0, hzn⟩
      left_inv := fun u => by ext; rfl
      right_inv := fun z => by ext; rfl }
  let _ : Fintype G := Fintype.ofEquiv S eGS.symm
  have hGcard : Nat.card G = n := by
    rw [Nat.card_eq_fintype_card, Fintype.card_congr eGS, Fintype.card_coe, hScard]
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := G)
  have hord : orderOf g = n := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, hGcard]
  refine ⟨(g.1 : L), ?_⟩
  rw [IsPrimitiveRoot.iff_def]
  refine ⟨g.2, fun l hl => ?_⟩
  have hgl : g ^ l = 1 := by ext; simpa using hl
  rw [← hord]; exact orderOf_dvd_of_pow_eq_one hgl

lemma prim_mod_prime {R' : Type*} [CommRing R'] [IsDedekindDomain R'] {P' : Ideal R'}
    [P'.IsMaximal] {n : ℕ} (hn : 0 < n) (hnP : (n : R') ∉ P') {z : R'} (hz : IsPrimitiveRoot z n) :
    IsPrimitiveRoot (Ideal.Quotient.mk P' z) n := by
  classical
  let _ : Field (R' ⧸ P') := Ideal.Quotient.field P'
  rw [IsPrimitiveRoot.iff_def]
  refine ⟨by rw [← map_pow, hz.pow_eq_one, map_one], fun l hl => ?_⟩
  by_contra hndvd
  set d := l % n
  have hd_pos : 0 < d := Nat.pos_of_ne_zero (mt Nat.dvd_of_mod_eq_zero hndvd)
  have hd_lt : d < n := Nat.mod_lt l hn
  have hzd : Ideal.Quotient.mk P' (z ^ d) = 1 := by
    rw [map_pow]
    have hl' : Ideal.Quotient.mk P' z ^ l = Ideal.Quotient.mk P' z ^ d := by
      conv_lhs => rw [← Nat.div_add_mod l n]
      rw [pow_add, pow_mul, ← map_pow, hz.pow_eq_one, map_one, one_pow, one_mul]
    rw [← hl', hl]
  have h1sub : (1 - z ^ d : R') ∈ P' := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, hzd, sub_self]
  have hprod_n : (n : R') = ∏ k ∈ Finset.Ico 1 n, (1 - z ^ k) := by
    have hX : (X ^ n - 1 : R'[X]) = ∏ k ∈ Finset.range n, (X - C (z ^ k)) := by
      let K' := FractionRing R'
      let f' : R' →+* K' := algebraMap R' K'
      have hf' : Function.Injective f' := IsFractionRing.injective R' K'
      apply Polynomial.map_injective f' hf'
      rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one,
        Polynomial.map_prod]
      simp_rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
      have hinj : ∀ i ∈ Finset.range n, ∀ j ∈ Finset.range n, f' (z ^ i) = f' (z ^ j) → i = j := by
        intro i hi j hj hij
        exact hz.injOn_pow (Finset.mem_coe.mpr hi) (Finset.mem_coe.mpr hj) (hf' hij)
      have hdvd_prod : (∏ k ∈ Finset.range n, (X - C (f' (z ^ k)))) ∣ (X ^ n - 1 : K'[X]) := by
        refine Finset.prod_dvd_of_coprime ?_ fun k _ => ?_
        · intro i hi j hj hij
          exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub
            (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr fun h => hij (hinj i hi j hj h)))
        · rw [Polynomial.dvd_iff_isRoot, IsRoot.def, eval_sub, eval_pow, eval_X, eval_one,
            ← map_pow, pow_right_comm, hz.pow_eq_one, one_pow, map_one, sub_self]
      have hmon1 : (X ^ n - 1 : K'[X]).Monic := Polynomial.monic_X_pow_sub_C 1 hn.ne'
      have hmon2 : (∏ k ∈ Finset.range n, (X - C (f' (z ^ k)))).Monic :=
        Polynomial.monic_prod_of_monic _ _ fun k _ => Polynomial.monic_X_sub_C _
      have hdeg1 : (X ^ n - 1 : K'[X]).natDegree = n := Polynomial.natDegree_X_pow_sub_C
      have hdeg2 : (∏ k ∈ Finset.range n, (X - C (f' (z ^ k)))).natDegree = n := by
        rw [Polynomial.natDegree_prod_of_monic _ _ fun k _ => Polynomial.monic_X_sub_C _]
        simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
      obtain ⟨qpoly, hqpoly⟩ := hdvd_prod
      have hqmon : qpoly.Monic := by
        have := congrArg Polynomial.leadingCoeff hqpoly
        rw [hmon1.leadingCoeff, Polynomial.leadingCoeff_mul, hmon2.leadingCoeff, one_mul] at this
        exact this.symm
      have hqdeg : qpoly.natDegree = 0 := by
        have := congrArg Polynomial.natDegree hqpoly
        rw [hdeg1, Polynomial.natDegree_mul hmon2.ne_zero hqmon.ne_zero, hdeg2] at this
        omega
      have hq1 : qpoly = 1 := Polynomial.eq_one_of_monic_natDegree_zero hqmon hqdeg
      rw [hqpoly, hq1, mul_one]
    have hfactor : (X - 1 : R'[X]) * (∑ i ∈ Finset.range n, X ^ i) =
        (X - 1) * ∏ k ∈ Finset.Ico 1 n, (X - C (z ^ k)) := by
      rw [mul_comm (X - 1), geom_sum_mul, hX]
      have hrange : Finset.range n = insert 0 (Finset.Ico 1 n) := by
        ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      rw [hrange, Finset.prod_insert (by simp), pow_zero, map_one]
    have hcancel : (∑ i ∈ Finset.range n, (X : R'[X]) ^ i) =
        ∏ k ∈ Finset.Ico 1 n, (X - C (z ^ k)) :=
      mul_left_cancel₀ (Polynomial.monic_X_sub_C (1 : R')).ne_zero hfactor
    have hev := congrArg (Polynomial.eval 1) hcancel
    simp only [Polynomial.eval_finsetSum, Polynomial.eval_pow, Polynomial.eval_X, one_pow,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, Polynomial.eval_prod,
      Polynomial.eval_sub, Polynomial.eval_C] at hev
    exact hev
  apply hnP
  rw [hprod_n]
  have hd_mem : d ∈ Finset.Ico 1 n := Finset.mem_Ico.mpr ⟨hd_pos, hd_lt⟩
  rw [← Finset.mul_prod_erase _ _ hd_mem]
  exact P'.mul_mem_right _ h1sub

/-- Helper: construct a multiplicative character on a finite field `F` from a primitive root `η`
    in a Dedekind domain `R` whose reduction mod `P` is primitive of order `d` dividing `|F| - 1`. -/
lemma exists_mulChar_lift {F : Type*} [Field F] [Fintype F]
    {R : Type*} [CommRing R] [IsDomain R] {Q : Type*} [Field Q]
    (mk : R →+* Q) (ι : F →+* Q) {d m : ℕ} (hd : 0 < d) (hm : 0 < m)
    (hdm : d * m = Fintype.card F - 1)
    {η : R} (hη : IsPrimitiveRoot η d) (hbarη : IsPrimitiveRoot (mk η) d) :
    ∃ χ : MulChar F R,
      (∀ x : F, mk (χ x) = ι x ^ m) ∧
      (∀ x : F, x ≠ 0 → χ x ^ d = 1) := by
  classical
  have hex : ∀ x : F, x ≠ 0 → ∃ t : ℕ, t < d ∧ (mk η) ^ t = ι x ^ m := by
    intro x hx
    let u : Fˣ := Units.mk0 x hx
    have hpow : (ι x ^ m) ^ d = 1 := by
      have hu : x ^ (Fintype.card F - 1) = 1 := by
        change (u : F) ^ (Fintype.card F - 1) = 1
        rw [← Fintype.card_units, ← Units.val_pow_eq_pow_val, pow_card_eq_one, Units.val_one]
      rw [← pow_mul, mul_comm, hdm, ← map_pow, hu, map_one]
    haveI : NeZero d := ⟨hd.ne'⟩
    exact hbarη.eq_pow_of_pow_eq_one hpow
  have hpow_mod : ∀ a b : ℕ, a % d = b % d → η ^ a = η ^ b := by
    intro a b hab
    have h1 : η ^ a = η ^ (a % d) := by
      conv_lhs => rw [← Nat.div_add_mod a d]
      rw [pow_add, pow_mul, hη.pow_eq_one, one_pow, one_mul]
    have h2 : η ^ b = η ^ (b % d) := by
      conv_lhs => rw [← Nat.div_add_mod b d]
      rw [pow_add, pow_mul, hη.pow_eq_one, one_pow, one_mul]
    rw [h1, h2, hab]
  let f : F → R := fun x => if hx : x = 0 then 0 else η ^ (hex x hx).choose
  let χ : MulChar F R :=
    { toFun := f
      map_one' := by
        simp only [f, dif_neg (one_ne_zero : (1 : F) ≠ 0)]
        have h1 : (mk η) ^ (hex 1 one_ne_zero).choose = 1 := by
          rw [(hex 1 one_ne_zero).choose_spec.2, map_one, one_pow]
        have hdvd : d ∣ (hex 1 one_ne_zero).choose := hbarη.dvd_of_pow_eq_one _ h1
        rw [Nat.eq_zero_of_dvd_of_lt hdvd (hex 1 one_ne_zero).choose_spec.1, pow_zero]
      map_mul' := fun x y => by
        by_cases hx : x = 0
        · simp [f, hx]
        · by_cases hy : y = 0
          · simp [f, hy]
          · have hxy : x * y ≠ 0 := mul_ne_zero hx hy
            simp only [f, dif_neg hx, dif_neg hy, dif_neg hxy, ← pow_add]
            have h1 : (mk η) ^ (hex (x * y) hxy).choose =
                (mk η) ^ ((hex x hx).choose + (hex y hy).choose) := by
              rw [pow_add, (hex (x * y) hxy).choose_spec.2, (hex x hx).choose_spec.2,
                (hex y hy).choose_spec.2, map_mul, mul_pow]
            have hmod : (hex (x * y) hxy).choose % d =
                ((hex x hx).choose + (hex y hy).choose) % d := by
              have := (hbarη.isOfFinOrder hd.ne').pow_inj_mod.mp h1
              rwa [← hbarη.eq_orderOf] at this
            exact hpow_mod _ _ hmod
      map_nonunit' := fun x hx => by
        have h0 : x = 0 := by rwa [isUnit_iff_ne_zero, not_not] at hx
        simp [f, h0] }
  refine ⟨χ, fun x => ?_, fun x hx => ?_⟩
  · by_cases hx : x = 0
    · simp [χ, f, hx, zero_pow hm.ne']
    · change mk (f x) = ι x ^ m
      simp only [f, dif_neg hx, map_pow]
      exact (hex x hx).choose_spec.2
  · change f x ^ d = 1
    simp only [f, dif_neg hx, pow_right_comm, hη.pow_eq_one, one_pow]

set_option maxHeartbeats 800000 in
/-- Valuation of a Jacobi sum at a prime ideal `𝔮` not over `p` in `CyclotomicField p ℚ`. -/
lemma pval_jacobiSum_eq {p q f : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    (hf_pos : 0 < f) (hp_dvd_qf1 : p ∣ q ^ f - 1)
    (𝔮 : Ideal (𝓞 (CyclotomicField p ℚ))) [h𝔮p : 𝔮.IsPrime] (h𝔮0 : 𝔮 ≠ ⊥)
    [h𝔮m : 𝔮.IsMaximal] [h𝔮over : 𝔮.LiesOver (Ideal.span {(q : ℤ)})]
    (hnp : (p : 𝓞 (CyclotomicField p ℚ)) ∉ 𝔮)
    (hq_mem : (q : 𝓞 (CyclotomicField p ℚ)) ∈ 𝔮) (he_eq : 𝔮.ramificationIdx ℤ = 1)
    {F : Type*} [Field F] [Fintype F] [CharP F q] (hFcard : Fintype.card F = q ^ f)
    (eF : (𝓞 (CyclotomicField p ℚ) ⧸ 𝔮) ≃+* F)
    (χ : MulChar F (𝓞 (CyclotomicField p ℚ)))
    (hχ_mk : ∀ x : F, eF (Ideal.Quotient.mk 𝔮 (χ x)) = x ^ ((q ^ f - 1) / p))
    (hχ_pow : ∀ x : F, x ≠ 0 → (χ x) ^ p = 1)
    (r' s' : ℕ) (hr'0 : 0 < r') (hr'p : r' < p) (hs'0 : 0 < s') (hs'p : s' < p) (hr's' : r' + s' ≠ p) :
    pval 𝔮 (jacobiSum (χ ^ (p - r')) (χ ^ (p - s'))) =
      ∑ i ∈ Finset.range f, ((q ^ i * r') % p + (q ^ i * s') % p) / p := by
  classical
  set K := CyclotomicField p ℚ
  have hq1 : 1 < q := hq.out.one_lt
  have hqf1 : 1 < q ^ f := one_lt_pow₀ hq1 hf_pos.ne'
  set m := (q ^ f - 1) / p
  have hm_mul : p * m = q ^ f - 1 := Nat.mul_div_cancel' hp_dvd_qf1
  have hm_pos : 0 < m :=
    Nat.pos_of_ne_zero fun hm0 => by rw [hm0, mul_zero] at hm_mul; omega
  let hζ := IsCyclotomicExtension.zeta_spec p ℚ K
  let ζO : 𝓞 K := hζ.toInteger
  have hζO : IsPrimitiveRoot ζO p := hζ.toInteger_isPrimitiveRoot
  -- Construct splitting field M over K of (X^(q^f - 1) - 1) * (X^q - 1)
  let polyM : K[X] := (X ^ (q ^ f - 1) - 1) * (X ^ q - 1)
  let M := polyM.SplittingField
  haveI : FiniteDimensional ℚ M := Module.Finite.trans K M
  haveI : NumberField M := NumberField.mk
  have hsp_M : (polyM.map (algebraMap K M)).Splits := Polynomial.SplittingField.splits polyM
  have hmap_polyM : polyM.map (algebraMap K M) = (X ^ (q ^ f - 1) - 1) * (X ^ q - 1) := by
    simp [polyM]
  rw [hmap_polyM] at hsp_M
  have hne_polyM : ((X ^ (q ^ f - 1) - 1 : M[X]) * (X ^ q - 1)) ≠ 0 :=
    mul_ne_zero (Polynomial.monic_X_pow_sub_C 1 (by omega)).ne_zero
      (Polynomial.monic_X_pow_sub_C 1 hq.out.ne_zero).ne_zero
  obtain ⟨ζqM, hζqM⟩ := exists_isPrimitiveRoot_of_splits hq.out.pos (hsp_M.of_dvd hne_polyM (dvd_mul_left _ _))
  obtain ⟨ηM, hηM⟩ := exists_isPrimitiveRoot_of_splits (by omega : 0 < q ^ f - 1) (hsp_M.of_dvd hne_polyM (dvd_mul_right _ _))
  have hζq_int : IsIntegral ℤ ζqM :=
    ⟨X ^ q - 1, Polynomial.monic_X_pow_sub_C 1 hq.out.ne_zero, by simp [hζqM.pow_eq_one]⟩
  have hη_int : IsIntegral ℤ ηM :=
    ⟨X ^ (q ^ f - 1) - 1, Polynomial.monic_X_pow_sub_C 1 (by omega), by simp [hηM.pow_eq_one]⟩
  let ζq : 𝓞 M := ⟨ζqM, hζq_int⟩
  let ηO : 𝓞 M := ⟨ηM, hη_int⟩
  have hζq : IsPrimitiveRoot ζq q := by
    rw [IsPrimitiveRoot.iff_def]
    exact ⟨Subtype.ext hζqM.pow_eq_one, fun l hl => hζqM.dvd_of_pow_eq_one l (congrArg Subtype.val hl)⟩
  have hηO : IsPrimitiveRoot ηO (q ^ f - 1) := by
    rw [IsPrimitiveRoot.iff_def]
    exact ⟨Subtype.ext hηM.pow_eq_one, fun l hl => hηM.dvd_of_pow_eq_one l (congrArg Subtype.val hl)⟩
  -- Pick prime ideal P of 𝓞 M lying over 𝔮
  let algKM : 𝓞 K →+* 𝓞 M := algebraMap (𝓞 K) (𝓞 M)
  have halg_inj : Function.Injective algKM := FaithfulSMul.algebraMap_injective (𝓞 K) (𝓞 M)
  haveI : Algebra.IsIntegral (𝓞 K) (𝓞 M) := Algebra.IsIntegral.tower_top ℤ
  have hker_le : RingHom.ker algKM ≤ 𝔮 := fun x hx => by
    rw [RingHom.mem_ker] at hx
    rw [halg_inj (hx.trans (map_zero algKM).symm)]; exact 𝔮.zero_mem
  obtain ⟨P, hP_prime, hP_comap⟩ :=
    Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain 𝔮 (S := 𝓞 M) hker_le
  have hP0 : P ≠ ⊥ := fun hbot => h𝔮0 (by
    rw [← hP_comap, hbot]; ext x; simp [halg_inj.eq_iff])
  haveI : P.IsMaximal := hP_prime.isMaximal hP0
  letI : Field (𝓞 M ⧸ P) := Ideal.Quotient.field P
  let ι : F →+* 𝓞 M ⧸ P :=
    (Ideal.quotientMap P algKM (le_of_eq hP_comap.symm)).comp eF.symm.toRingHom
  have hι_mk : ∀ x : 𝓞 K, ι (eF (Ideal.Quotient.mk 𝔮 x)) = Ideal.Quotient.mk P (algKM x) := fun x => by
    simp [ι]
  have hPq : (q : 𝓞 M) ∈ P := by
    have : (q : 𝓞 K) ∈ P.comap algKM := hP_comap.symm ▸ hq_mem
    simpa [Ideal.mem_comap] using this
  have hP_not_qf1 : ((q ^ f - 1 : ℕ) : 𝓞 M) ∉ P := by
    intro hmem
    have hqf_mem : ((q ^ f : ℕ) : 𝓞 M) ∈ P := by
      rw [Nat.cast_pow]; exact P.pow_mem_of_mem hPq f hf_pos
    have h1_mem : (1 : 𝓞 M) ∈ P := by
      have hsub : ((q ^ f : ℕ) : 𝓞 M) - ((q ^ f - 1 : ℕ) : 𝓞 M) = 1 := by
        rw [Nat.cast_sub hqf1.le, Nat.cast_one, sub_sub_cancel]
      rw [← hsub]; exact P.sub_mem hqf_mem hmem
    exact hP_prime.ne_top (Ideal.eq_top_of_isUnit_mem P h1_mem isUnit_one)
  have hbarη : IsPrimitiveRoot (Ideal.Quotient.mk P ηO) (q ^ f - 1) :=
    prim_mod_prime (by omega) hP_not_qf1 hηO
  obtain ⟨ω, hω_mk1, hω_pow_elem⟩ :=
    exists_mulChar_lift (Ideal.Quotient.mk P) ι (d := q ^ f - 1) (m := 1)
      (by omega) Nat.one_pos (by rw [mul_one, hFcard]) hηO hbarη
  have hω_mk : ∀ x : F, Ideal.Quotient.mk P (ω x) = ι x := fun x => by simpa using hω_mk1 x
  have hω_pow_one : ω ^ (q ^ f - 1) = 1 := by
    apply MulChar.ext; intro u
    rw [MulChar.pow_apply' _ (by omega), MulChar.one_apply u.isUnit]
    exact hω_pow_elem (u : F) u.ne_zero
  -- Show χ.ringHomComp algKM = ω ^ m
  have hχ_eq_ωm : χ.ringHomComp algKM = ω ^ m := by
    have hPnp : (p : 𝓞 M) ∉ P := fun hmem => hnp (by
      have : (p : 𝓞 K) ∈ P.comap algKM := by simpa [Ideal.mem_comap] using hmem
      rwa [hP_comap] at this)
    have hζM_prim : IsPrimitiveRoot (algKM ζO) p := hζO.map_of_injective halg_inj
    have hbarζM_prim : IsPrimitiveRoot (Ideal.Quotient.mk P (algKM ζO)) p :=
      prim_mod_prime hp.out.pos hPnp hζM_prim
    ext u
    have hL : (χ.ringHomComp algKM) (u : F) = algKM (χ (u : F)) := rfl
    have hR : (ω ^ m) (u : F) = (ω (u : F)) ^ m := MulChar.pow_apply' ω hm_pos.ne' (u : F)
    rw [hL, hR]
    have hL_pow : (algKM (χ (u : F))) ^ p = 1 := by
      rw [← map_pow, hχ_pow (u : F) u.ne_zero, map_one]
    have hR_pow : ((ω (u : F)) ^ m) ^ p = 1 := by
      rw [← pow_mul, mul_comm m p, hm_mul]
      exact hω_pow_elem (u : F) u.ne_zero
    have hζM_field : IsPrimitiveRoot ((algKM ζO : 𝓞 M) : M) p :=
      hζM_prim.map_of_injective (FaithfulSMul.algebraMap_injective (𝓞 M) M)
    have hL_powM : ((algKM (χ (u : F)) : 𝓞 M) : M) ^ p = 1 := by
      rw [← map_pow (algebraMap (𝓞 M) M), hL_pow, map_one]
    have hR_powM : (((ω (u : F)) ^ m : 𝓞 M) : M) ^ p = 1 := by
      rw [← map_pow (algebraMap (𝓞 M) M), hR_pow, map_one]
    obtain ⟨a, ha_lt, ha_eq⟩ := hζM_field.eq_pow_of_pow_eq_one hL_powM
    obtain ⟨b, hb_lt, hb_eq⟩ := hζM_field.eq_pow_of_pow_eq_one hR_powM
    have haO : algKM (χ (u : F)) = (algKM ζO) ^ a :=
      FaithfulSMul.algebraMap_injective (𝓞 M) M (by simpa using ha_eq.symm)
    have hbO : (ω (u : F)) ^ m = (algKM ζO) ^ b :=
      FaithfulSMul.algebraMap_injective (𝓞 M) M (by simpa using hb_eq.symm)
    rw [haO, hbO]
    have hmk_eq : Ideal.Quotient.mk P ((algKM ζO) ^ a) = Ideal.Quotient.mk P ((algKM ζO) ^ b) := by
      rw [← haO, ← hbO, ← hι_mk, hχ_mk, map_pow, map_pow, hω_mk]
    rw [map_pow, map_pow] at hmk_eq
    have hab : a = b := hbarζM_prim.injOn_pow
      (Finset.mem_coe.mpr (Finset.mem_range.mpr ha_lt))
      (Finset.mem_coe.mpr (Finset.mem_range.mpr hb_lt)) hmk_eq
    rw [hab]
  -- Obtain Frobenius-invariant primitive additive character ψ : AddChar F (𝓞 M)
  obtain ⟨ψ, hψ, hψf, hψpow⟩ := exists_frob_addChar hf_pos hFcard hζq
  set t' := (r' + s') % p
  have ht'0 : 0 < t' := by
    by_contra h0; push Not at h0
    obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero (by omega : (r' + s') % p = 0)
    have hk1 : k = 1 := by nlinarith
    subst hk1; omega
  have ht'p : t' < p := Nat.mod_lt _ hp.out.pos
  have hmap_jac : algKM (jacobiSum (χ ^ (p - r')) (χ ^ (p - s'))) =
      jacobiSum (ω ^ (q ^ f - 1 - r' * m)) (ω ^ (q ^ f - 1 - s' * m)) := by
    rw [← jacobiSum_ringHomComp, ← MulChar.ringHomComp_pow, ← MulChar.ringHomComp_pow,
      hχ_eq_ωm, ← pow_mul, ← pow_mul]
    have h1 : m * (p - r') = q ^ f - 1 - r' * m := by
      rw [Nat.mul_sub_left_distrib, mul_comm m p, hm_mul, mul_comm m r']
    have h2 : m * (p - s') = q ^ f - 1 - s' * m := by
      rw [Nat.mul_sub_left_distrib, mul_comm m p, hm_mul, mul_comm m s']
    rw [h1, h2]
  have hprod_char : ω ^ (q ^ f - 1 - r' * m) * ω ^ (q ^ f - 1 - s' * m) =
      ω ^ (q ^ f - 1 - t' * m) := by
    rw [← pow_add]
    by_cases hlt : r' + s' < p
    · have ht'_eq : t' = r' + s' := Nat.mod_eq_of_lt hlt
      have hexp : (q ^ f - 1 - r' * m) + (q ^ f - 1 - s' * m) =
          (q ^ f - 1) + (q ^ f - 1 - t' * m) := by
        have hr1 : r' * m ≤ q ^ f - 1 := by nlinarith
        have hs1 : s' * m ≤ q ^ f - 1 := by nlinarith
        have ht_le : t' * m ≤ q ^ f - 1 := by nlinarith
        have ht1 : t' * m = r' * m + s' * m := by rw [ht'_eq, add_mul]
        omega
      rw [hexp, pow_add, hω_pow_one, one_mul]
    · have ht'_eq : t' = r' + s' - p := by
        calc t' = (r' + s') % p := rfl
          _ = (p + (r' + s' - p)) % p := by congr 1; omega
          _ = (r' + s' - p) % p := Nat.add_mod_left _ _
          _ = r' + s' - p := Nat.mod_eq_of_lt (by omega)
      have hexp : (q ^ f - 1 - r' * m) + (q ^ f - 1 - s' * m) = q ^ f - 1 - t' * m := by
        have hr1 : r' * m ≤ q ^ f - 1 := by nlinarith
        have hs1 : s' * m ≤ q ^ f - 1 := by nlinarith
        have ht1 : t' * m + (q ^ f - 1) = r' * m + s' * m := by
          rw [ht'_eq, ← hm_mul, Nat.sub_mul, add_mul]
          have : p * m ≤ r' * m + s' * m := by rw [← add_mul]; exact Nat.mul_le_mul_right m (by omega)
          omega
        omega
      rw [hexp]
  have hω_ne : ∀ k : ℕ, 0 < k → k < q ^ f - 1 → ω ^ k ≠ 1 := by
    intro k hk0 hklt h1
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
    have hgk : (g : F) ^ k ≠ 1 := by
      intro h
      have hord : orderOf g = q ^ f - 1 := by
        rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, Fintype.card_units, hFcard]
      have hg_pow : g ^ k = 1 := Units.ext (by simpa using h)
      have := Nat.le_of_dvd hk0 (orderOf_dvd_of_pow_eq_one hg_pow); omega
    have hval := congrArg (Ideal.Quotient.mk P) (DFunLike.congr_fun h1 (g : F))
    rw [MulChar.pow_apply' _ hk0.ne', map_pow, hω_mk, ← map_pow, MulChar.one_apply g.isUnit, map_one] at hval
    exact hgk (ι.injective (hval.trans (map_one ι).symm))
  have hrm_pos : 0 < r' * m := Nat.mul_pos hr'0 hm_pos
  have hrm_lt : r' * m < q ^ f - 1 := by nlinarith
  have hsm_pos : 0 < s' * m := Nat.mul_pos hs'0 hm_pos
  have hsm_lt : s' * m < q ^ f - 1 := by nlinarith
  have htm_pos : 0 < t' * m := Nat.mul_pos ht'0 hm_pos
  have htm_lt : t' * m < q ^ f - 1 := by nlinarith
  have hne_prod : ω ^ (q ^ f - 1 - r' * m) * ω ^ (q ^ f - 1 - s' * m) ≠ 1 := by
    rw [hprod_char]; exact hω_ne _ (by omega) (by omega)
  have hjac_rel := jacobiSum_mul_nontrivial hne_prod ψ
  rw [hprod_char] at hjac_rel
  have hcard_ne : (Fintype.card F : 𝓞 M) ≠ 0 := by
    rw [hFcard, Nat.cast_pow]; exact pow_ne_zero f (Nat.cast_ne_zero.mpr hq.out.ne_zero)
  have hgr_ne := gaussSum_ne_zero_of_nontrivial hcard_ne (hω_ne (q ^ f - 1 - r' * m) (by omega) (by omega)) hψ
  have hgs_ne := gaussSum_ne_zero_of_nontrivial hcard_ne (hω_ne (q ^ f - 1 - s' * m) (by omega) (by omega)) hψ
  have hgt_ne := gaussSum_ne_zero_of_nontrivial hcard_ne (hω_ne (q ^ f - 1 - t' * m) (by omega) (by omega)) hψ
  have hjacM_ne : jacobiSum (ω ^ (q ^ f - 1 - r' * m)) (ω ^ (q ^ f - 1 - s' * m)) ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hjac_rel; exact mul_ne_zero hgr_ne hgs_ne hjac_rel.symm
  have hjacK_ne : jacobiSum (χ ^ (p - r')) (χ ^ (p - s')) ≠ 0 := fun h0 =>
    hjacM_ne (by rw [← hmap_jac, h0, map_zero])
  have hvp := congrArg (pval P) hjac_rel
  rw [pval_mul hgt_ne hjacM_ne, pval_mul hgr_ne hgs_ne,
    pval_gaussSum_eq hf_pos hFcard ι hω_mk hζq hψ hψf hψpow _ hrm_pos hrm_lt,
    pval_gaussSum_eq hf_pos hFcard ι hω_mk hζq hψ hψf hψpow _ hsm_pos hsm_lt,
    pval_gaussSum_eq hf_pos hFcard ι hω_mk hζq hψ hψf hψpow _ htm_pos htm_lt] at hvp
  set eK := (normalizedFactors (𝔮.map algKM)).count P
  have hlift_jac : pval P (algKM (jacobiSum (χ ^ (p - r')) (χ ^ (p - s')))) =
      eK * pval 𝔮 (jacobiSum (χ ^ (p - r')) (χ ^ (p - s'))) :=
    pval_map_eq_ramIdx_mul algKM halg_inj hP_comap _ hjacK_ne
  have hlift_q : pval P (q : 𝓞 M) = eK * pval 𝔮 (q : 𝓞 K) := by
    simpa using pval_map_eq_ramIdx_mul algKM halg_inj hP_comap (q : 𝓞 K)
      (Nat.cast_ne_zero.mpr hq.out.ne_zero)
  have hq_val_K : pval 𝔮 (q : 𝓞 K) = 1 := by
    have hspan : (Ideal.span {(q : ℤ)}).map (algebraMap ℤ (𝓞 K)) = Ideal.span {(q : 𝓞 K)} := by
      rw [Ideal.map_span, Set.image_singleton]; simp
    have hmap_ne : (Ideal.span {(q : ℤ)}).map (algebraMap ℤ (𝓞 K)) ≠ ⊥ := by
      rw [hspan, Ne, Ideal.span_singleton_eq_bot]; exact Nat.cast_ne_zero.mpr hq.out.ne_zero
    have hram := IsDedekindDomain.ramificationIdx_eq_normalizedFactors_count
      (Ideal.span {(q : ℤ)}) 𝔮 hmap_ne
    rw [hspan] at hram
    unfold pval
    rw [← hram]; exact he_eq
  have hq_val_M : pval P (q : 𝓞 M) = (q - 1) * pval P (1 - ζq) := by
    have hq_prod : (q : 𝓞 M) = ∏ z ∈ primitiveRoots q (𝓞 M), (1 - z) := by
      have hpoly := Polynomial.cyclotomic_eq_prod_X_sub_primitiveRoots hζq
      have hev := congrArg (Polynomial.eval 1) hpoly
      simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
        Polynomial.eval_one_cyclotomic_prime] at hev
      exact hev
    have hdvd_sub : ∀ z ∈ primitiveRoots q (𝓞 M), pval P (1 - z) = pval P (1 - ζq) := by
      intro z hz
      have hz_prim : IsPrimitiveRoot z q := (mem_primitiveRoots hq.out.pos).mp hz
      obtain ⟨j, hj_lt, rfl⟩ := hζq.eq_pow_of_pow_eq_one hz_prim.pow_eq_one
      have hj_pos : 0 < j := Nat.pos_of_ne_zero fun hj0 => by
        subst hj0; rw [pow_zero] at hz_prim; exact hz_prim.ne_one hq1 rfl
      have hne1 : (1 - ζq : 𝓞 M) ≠ 0 := sub_ne_zero.mpr (hζq.ne_one hq1).symm
      have hnej : (1 - ζq ^ j : 𝓞 M) ≠ 0 := sub_ne_zero.mpr (hz_prim.ne_one hq1).symm
      have h1 : (1 - ζq) ∣ (1 - ζq ^ j) := ⟨∑ k ∈ Finset.range j, ζq ^ k, by rw [mul_comm, geom_sum_mul_neg]⟩
      have ⟨k, hk⟩ : ∃ k, (j * k) % q = 1 := ⟨(j : ZMod q)⁻¹.val, by
        have hju : (j : ZMod q) ≠ 0 := by
          rw [Ne, ZMod.natCast_eq_zero_iff]; exact Nat.not_dvd_of_pos_of_lt hj_pos hj_lt
        have hv := congrArg ZMod.val (mul_inv_cancel₀ hju)
        rwa [ZMod.val_mul, ZMod.val_one, ZMod.val_natCast, Nat.mod_mul_mod] at hv⟩
      have h2 : (1 - ζq ^ j) ∣ (1 - ζq) := by
        have hpow : (ζq ^ j) ^ k = ζq := by
          rw [← pow_mul, ← Nat.div_add_mod (j * k) q, pow_add, pow_mul, hζq.pow_eq_one,
            one_pow, one_mul, hk, pow_one]
        conv_rhs => rw [← hpow]
        exact ⟨∑ i ∈ Finset.range k, (ζq ^ j) ^ i, by rw [mul_comm, geom_sum_mul_neg]⟩
      exact le_antisymm (pval_le_of_dvd hne1 h2) (pval_le_of_dvd hnej h1)
    rw [hq_prod, pval_prod]
    · rw [Finset.sum_congr rfl hdvd_sub, Finset.sum_const, hζq.card_primitiveRoots,
        Nat.totient_prime hq.out, smul_eq_mul]
    · intro z hz
      exact sub_ne_zero.mpr (((mem_primitiveRoots hq.out.pos).mp hz).ne_one hq1).symm
  have heK_eq : eK = (q - 1) * pval P (1 - ζq) := by rw [hq_val_K, mul_one] at hlift_q; omega
  have he_pos : 0 < pval P (1 - ζq) := Nat.pos_of_ne_zero fun h0 => by
    have hq0 : pval P (q : 𝓞 M) = 0 := by rw [hq_val_M, h0, mul_zero]
    have hspan_ne : Ideal.span {(q : 𝓞 M)} ≠ 0 :=
      mt Ideal.span_singleton_eq_bot.mp (Nat.cast_ne_zero.mpr hq.out.ne_zero)
    have hdvd : P ∣ Ideal.span {(q : 𝓞 M)} :=
      Ideal.dvd_iff_le.mpr (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hPq))
    have hirr : Irreducible P := (Ideal.prime_of_isPrime hP0 hP_prime).irreducible
    obtain ⟨Q, hQmem, hQassoc⟩ := exists_mem_normalizedFactors_of_dvd hspan_ne hirr hdvd
    have hQeq : Q = P := (associated_iff_eq.mp hQassoc).symm
    rw [hQeq] at hQmem
    have : 0 < pval P (q : 𝓞 M) := Multiset.count_pos.mpr hQmem
    omega
  rw [← hmap_jac, hlift_jac, heK_eq] at hvp
  have hcancel_e : (q - 1) * pval 𝔮 (jacobiSum (χ ^ (p - r')) (χ ^ (p - s'))) + digitSum q (t' * m) =
      digitSum q (r' * m) + digitSum q (s' * m) := by
    apply Nat.eq_of_mul_eq_mul_left he_pos; linarith only [hvp]
  have hdr := digitSum_mul_div_prime q f p r' hq1 hp.out.pos hr'p hp_dvd_qf1
  have hds := digitSum_mul_div_prime q f p s' hq1 hp.out.pos hs'p hp_dvd_qf1
  have hdt := digitSum_mul_div_prime q f p t' hq1 hp.out.pos ht'p hp_dvd_qf1
  have hmul_p : p * ((q - 1) * pval 𝔮 (jacobiSum (χ ^ (p - r')) (χ ^ (p - s')))) +
      p * digitSum q (t' * m) = p * digitSum q (r' * m) + p * digitSum q (s' * m) := by
    have := congrArg (p * ·) hcancel_e; linarith only [this]
  rw [hdr, hds, hdt] at hmul_p
  have hstep_sum : ∀ i ∈ Finset.range f,
      p * (((q ^ i * r') % p + (q ^ i * s') % p) / p) + (q ^ i * t') % p =
      (q ^ i * r') % p + (q ^ i * s') % p := by
    intro i _
    have htmod : (q ^ i * t') % p = ((q ^ i * r') % p + (q ^ i * s') % p) % p := by
      rw [Nat.mul_mod, show t' % p = (r' + s') % p from Nat.mod_mod _ _,
        ← Nat.mul_mod, mul_add, Nat.add_mod]
    rw [htmod, Nat.div_add_mod]
  have hsum_id := Finset.sum_congr rfl hstep_sum
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib] at hsum_id
  have hpm_pos : 0 < p * (q - 1) := Nat.mul_pos hp.out.pos (by omega)
  apply Nat.eq_of_mul_eq_mul_left hpm_pos
  have h1 := congrArg ((q - 1) * ·) hsum_id
  linarith

/-- Helper for `stickelberger_prime` with an opaque finite field `F` isomorphic to `𝓞 K ⧸ 𝔮`. -/
lemma stickelberger_prime_aux {p q f : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    (hf_pos : 0 < f) (hf_eq : f = orderOf (q : ZMod p))
    (hcop : q.Coprime p) (hp_dvd_qf1 : p ∣ q ^ f - 1)
    (𝔮 : Ideal (𝓞 (CyclotomicField p ℚ))) [h𝔮p : 𝔮.IsPrime] (h𝔮0 : 𝔮 ≠ ⊥)
    [h𝔮m : 𝔮.IsMaximal] [h𝔮over : 𝔮.LiesOver (Ideal.span {(q : ℤ)})]
    (hnp : (p : 𝓞 (CyclotomicField p ℚ)) ∉ 𝔮)
    (hq_mem : (q : 𝓞 (CyclotomicField p ℚ)) ∈ 𝔮) (he_eq : 𝔮.ramificationIdx ℤ = 1)
    {F : Type*} [Field F] [Fintype F] [CharP F q] (hFcard : Fintype.card F = q ^ f)
    (eF : (𝓞 (CyclotomicField p ℚ) ⧸ 𝔮) ≃+* F)
    (r s : ℕ) (hr0 : 0 < r) (hrp : r < p) (hs0 : 0 < s) (hsp : s < p) (hrs : r + s ≠ p) :
    Submodule.IsPrincipal
      (∏ a : (ZMod p)ˣ,
        (((IsCyclotomicExtension.Rat.galEquivZMod p (CyclotomicField p ℚ)).symm a⁻¹) • 𝔮) ^
          (((r * a.val.val) % p + (s * a.val.val) % p) / p)) := by
  classical
  set K := CyclotomicField p ℚ
  haveI : IsGalois ℚ K := IsCyclotomicExtension.isGalois {p} ℚ K
  let hζ := IsCyclotomicExtension.zeta_spec p ℚ K
  let ζO : 𝓞 K := hζ.toInteger
  have hζO : IsPrimitiveRoot ζO p := hζ.toInteger_isPrimitiveRoot
  have hq1 : 1 < q := hq.out.one_lt
  have hqf1 : 1 < q ^ f := one_lt_pow₀ hq1 hf_pos.ne'
  set m := (q ^ f - 1) / p
  have hm_mul : p * m = q ^ f - 1 := Nat.mul_div_cancel' hp_dvd_qf1
  have hm_pos : 0 < m :=
    Nat.pos_of_ne_zero fun hm0 => by rw [hm0, mul_zero] at hm_mul; omega
  have hbarζ_q : IsPrimitiveRoot (Ideal.Quotient.mk 𝔮 ζO) p :=
    prim_mod_prime hp.out.pos hnp hζO
  have hbarζ : IsPrimitiveRoot (eF (Ideal.Quotient.mk 𝔮 ζO)) p :=
    hbarζ_q.map_of_injective eF.injective
  obtain ⟨χ, hχ_mk, hχ_pow⟩ :=
    exists_mulChar_lift (eF.toRingHom.comp (Ideal.Quotient.mk 𝔮)) (RingHom.id F)
      hp.out.pos hm_pos (by rw [hm_mul, hFcard]) hζO hbarζ
  have hχ_pow_p : χ ^ p = 1 := by
    apply MulChar.ext; intro u
    rw [MulChar.pow_apply' _ hp.out.ne_zero, MulChar.one_apply u.isUnit]
    exact hχ_pow (u : F) u.ne_zero
  set J : 𝓞 K := jacobiSum (χ ^ (p - r)) (χ ^ (p - s))
  have hJ_mul : J * jacobiSum (χ ^ r) (χ ^ s) = (q ^ f : 𝓞 K) := by
    apply FaithfulSMul.algebraMap_injective (𝓞 K) K
    rw [map_mul, map_pow, map_natCast, ← Nat.cast_pow, ← hFcard]
    let χK : MulChar F K := χ.ringHomComp (algebraMap (𝓞 K) K)
    have hK_eq : algebraMap (𝓞 K) K J = jacobiSum (χK ^ (p - r)) (χK ^ (p - s)) := by
      simp [J, χK, ← jacobiSum_ringHomComp, MulChar.ringHomComp_pow]
    have hK_eq' : algebraMap (𝓞 K) K (jacobiSum (χ ^ r) (χ ^ s)) = jacobiSum (χK ^ r) (χK ^ s) := by
      simp [χK, ← jacobiSum_ringHomComp, MulChar.ringHomComp_pow]
    have hχK_pow : χK ^ p = 1 := by
      change (χ.ringHomComp (algebraMap (𝓞 K) K)) ^ p = 1
      rw [MulChar.ringHomComp_pow, hχ_pow_p]; ext u; simp [MulChar.ringHomComp]
    have hinv_r : (χK ^ (p - r))⁻¹ = χK ^ r := by
      rw [inv_eq_iff_mul_eq_one, ← pow_add, Nat.sub_add_cancel hrp.le, hχK_pow]
    have hinv_s : (χK ^ (p - s))⁻¹ = χK ^ s := by
      rw [inv_eq_iff_mul_eq_one, ← pow_add, Nat.sub_add_cancel hsp.le, hχK_pow]
    have hχK_ne : ∀ k : ℕ, 0 < k → k < p → χK ^ k ≠ 1 := by
      intro k hk0 hkp h1
      obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
      have hgk : (g : F) ^ (m * k) ≠ 1 := by
        intro h
        have hord : orderOf g = q ^ f - 1 := by
          rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, Fintype.card_units, hFcard]
        have hg_pow : g ^ (m * k) = 1 := Units.ext (by simpa using h)
        have := Nat.le_of_dvd (Nat.mul_pos hm_pos hk0) (orderOf_dvd_of_pow_eq_one hg_pow)
        nlinarith
      have hval := DFunLike.congr_fun h1 (g : F)
      rw [MulChar.pow_apply' _ hk0.ne', MulChar.one_apply g.isUnit] at hval
      have hvalO : (χ (g : F)) ^ k = 1 := FaithfulSMul.algebraMap_injective (𝓞 K) K (by simpa [χK] using hval)
      have hmk := congrArg (fun z => eF (Ideal.Quotient.mk 𝔮 z)) hvalO
      simp only [map_pow, map_one] at hmk
      rw [show eF (Ideal.Quotient.mk 𝔮 (χ (g : F))) = (g : F) ^ m from hχ_mk (g : F), ← pow_mul] at hmk
      exact hgk hmk
    have hχK_prod_ne : χK ^ (p - r) * χK ^ (p - s) ≠ 1 := by
      rw [← pow_add]
      by_cases hlt : r + s < p
      · rw [show (p - r) + (p - s) = p + (p - (r + s)) by omega, pow_add, hχK_pow, one_mul]
        exact hχK_ne _ (by omega) (by omega)
      · rw [show (p - r) + (p - s) = 2 * p - (r + s) by omega]
        exact hχK_ne _ (by omega) (by omega)
    rw [hK_eq, hK_eq', ← hinv_r, ← hinv_s]
    have hrc : ringChar K ≠ ringChar F := by
      rw [ringChar.eq_iff.mpr inferInstance, ringChar.eq_iff.mpr (inferInstance : CharP F q)]
      exact hq.out.ne_zero.symm
    exact jacobiSum_mul_jacobiSum_inv hrc (hχK_ne _ (by omega) (by omega))
      (hχK_ne _ (by omega) (by omega)) hχK_prod_ne
  have hJ_ne0 : J ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hJ_mul
    exact (pow_ne_zero f (Nat.cast_ne_zero.mpr hq.out.ne_zero)) hJ_mul.symm
  let σ : (ZMod p)ˣ → Gal(K/ℚ) := (IsCyclotomicExtension.Rat.galEquivZMod p K).symm
  have hσ_smul_J : ∀ b : (ZMod p)ˣ,
      (σ b) • J = jacobiSum (χ ^ (p - (b.val.val * r) % p)) (χ ^ (p - (b.val.val * s) % p)) := by
    intro b
    let e : 𝓞 K ≃+* 𝓞 K := RingOfIntegers.mapRingEquiv (σ b).toRingEquiv
    have he_smul : ∀ x : 𝓞 K, (σ b) • x = e x := fun _ => rfl
    have hcomp : χ.ringHomComp e.toRingHom = χ ^ b.val.val := by
      apply MulChar.ext; intro u
      have hbpos : b.val.val ≠ 0 := fun h0 => Units.ne_zero b ((ZMod.val_eq_zero _).mp h0)
      change e (χ (u : F)) = (χ ^ b.val.val) (u : F)
      rw [MulChar.pow_apply' _ hbpos, ← he_smul,
        IsCyclotomicExtension.Rat.galEquivZMod_smul_of_pow_eq p K (σ b) (hχ_pow (u : F) u.ne_zero),
        MulEquiv.apply_symm_apply]
    have hJ_map : e J = jacobiSum ((χ ^ (p - r)).ringHomComp e.toRingHom) ((χ ^ (p - s)).ringHomComp e.toRingHom) :=
      (jacobiSum_ringHomComp _ _ e.toRingHom).symm
    rw [he_smul, hJ_map, ← MulChar.ringHomComp_pow, ← MulChar.ringHomComp_pow, hcomp, ← pow_mul, ← pow_mul]
    have hpow_mod : ∀ k : ℕ, χ ^ k = χ ^ (k % p) := fun k => by
      conv_lhs => rw [← Nat.div_add_mod k p]
      rw [pow_add, pow_mul, hχ_pow_p, one_pow, one_mul]
    have hmod_sub : ∀ c : ℕ, 0 < c → c < p → (b.val.val * (p - c)) % p = p - (b.val.val * c) % p := by
      intro c hc0 hcp
      have hbc_ne : (b.val.val * c) % p ≠ 0 := by
        intro h0
        rcases hp.out.dvd_mul.mp (Nat.dvd_of_mod_eq_zero h0) with h1 | h2
        · exact Units.ne_zero b (by rw [← ZMod.natCast_zmod_val b.val, ZMod.natCast_eq_zero_iff]; exact h1)
        · have := Nat.le_of_dvd hc0 h2; omega
      have hadd : (b.val.val * (p - c) + b.val.val * c) % p = 0 := by
        rw [← mul_add, Nat.sub_add_cancel hcp.le, Nat.mul_mod_left]
      have hlt1 : (b.val.val * (p - c)) % p < p := Nat.mod_lt _ hp.out.pos
      have hlt2 : (b.val.val * c) % p < p := Nat.mod_lt _ hp.out.pos
      rw [Nat.add_mod] at hadd
      obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero hadd
      have hk1 : k = 1 := by
        rcases k with _ | _ | k
        · rw [mul_zero] at hk; omega
        · rfl
        · rw [Nat.mul_succ, Nat.mul_succ] at hk; omega
      rw [hk1, mul_one] at hk; omega
    rw [hpow_mod (b.val.val * (p - r)), hpow_mod (b.val.val * (p - s)),
      hmod_sub r hr0 hrp, hmod_sub s hs0 hsp]
  let RHS : Ideal (𝓞 K) :=
    ∏ a : (ZMod p)ˣ, (σ a⁻¹ • 𝔮) ^ (((r * a.val.val) % p + (s * a.val.val) % p) / p)
  have hσ_ne0 : ∀ a : (ZMod p)ˣ, σ a⁻¹ • 𝔮 ≠ ⊥ := fun a hbot => h𝔮0 (by
    have : σ a • (σ a⁻¹ • 𝔮) = 𝔮 := by rw [← mul_smul, ← map_mul, mul_inv_cancel, map_one, one_smul]
    rw [← this, hbot, smul_ideal_eq_map, Ideal.map_bot])
  have hRHS_ne0 : RHS ≠ ⊥ := Finset.prod_ne_zero_iff.mpr fun a _ => pow_ne_zero _ (hσ_ne0 a)
  have hspan_eq : Ideal.span {J} = RHS := by
    have hL_ne0 : Ideal.span {J} ≠ 0 := mt Ideal.span_singleton_eq_bot.mp hJ_ne0
    rw [← associated_iff_eq.mp (prod_normalizedFactors hL_ne0),
        ← associated_iff_eq.mp (prod_normalizedFactors hRHS_ne0)]
    congr 1
    ext P'
    by_cases hP'_ok : P'.IsPrime ∧ P' ≠ ⊥
    · have hRHS_count : (normalizedFactors RHS).count P' =
          ∑ a : (ZMod p)ˣ,
            if σ a⁻¹ • 𝔮 = P' then ((r * a.val.val) % p + (s * a.val.val) % p) / p else 0 := by
        have hcount_finprod : ∀ (S : Finset (ZMod p)ˣ),
            (normalizedFactors (∏ a ∈ S, (σ a⁻¹ • 𝔮) ^ (((r * a.val.val) % p + (s * a.val.val) % p) / p))).count P' =
            ∑ a ∈ S, if σ a⁻¹ • 𝔮 = P' then ((r * a.val.val) % p + (s * a.val.val) % p) / p else 0 := by
          intro S
          induction S using Finset.induction with
          | empty =>
            simp only [Finset.prod_empty, Finset.sum_empty, normalizedFactors_one, Multiset.count_zero]
          | insert a S ha ih =>
            have h2 : (∏ x ∈ S, (σ x⁻¹ • 𝔮) ^ (((r * x.val.val) % p + (s * x.val.val) % p) / p)) ≠ ⊥ :=
              Finset.prod_ne_zero_iff.mpr fun x _ => pow_ne_zero _ (hσ_ne0 x)
            rw [Finset.prod_insert ha, Finset.sum_insert ha,
              normalizedFactors_mul (pow_ne_zero _ (hσ_ne0 a)) h2, Multiset.count_add, ih,
              normalizedFactors_pow, Multiset.count_nsmul]
            have hσa_prime : (σ a⁻¹ • 𝔮).IsPrime := by
              rw [smul_ideal_eq_map]; exact Ideal.map_isPrime_of_equiv (RingOfIntegers.mapRingEquiv (σ a⁻¹).toRingEquiv)
            have hσa_irr : Irreducible (σ a⁻¹ • 𝔮) := (Ideal.prime_of_isPrime (hσ_ne0 a) hσa_prime).irreducible
            rw [normalizedFactors_irreducible hσa_irr, normalize_eq, Multiset.count_singleton]
            by_cases heq : σ a⁻¹ • 𝔮 = P'
            · simp [heq]
            · simp [heq, Ne.symm heq]
        exact hcount_finprod Finset.univ
      rw [hRHS_count]
      by_cases hP'_over : (q : 𝓞 K) ∈ P'
      · have hP'_under : Ideal.under ℤ P' = Ideal.span {(q : ℤ)} := by
          have hle : Ideal.span {(q : ℤ)} ≤ Ideal.under ℤ P' :=
            Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (by simpa [Ideal.mem_comap] using hP'_over))
          have hqm : (Ideal.span {(q : ℤ)}).IsMaximal :=
            PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.mp hq.out).irreducible
          haveI : P'.IsPrime := hP'_ok.1
          exact (hqm.eq_of_le (inferInstance : (Ideal.under ℤ P').IsPrime).ne_top hle).symm
        haveI : P'.IsPrime := hP'_ok.1
        haveI : P'.LiesOver (Ideal.span {(q : ℤ)}) := ⟨hP'_under.symm⟩
        obtain ⟨τ, hτ⟩ := Ideal.exists_smul_eq_of_isGaloisGroup (Ideal.span {(q : ℤ)}) 𝔮 P' (G := Gal(K/ℚ))
        let b : (ZMod p)ˣ := (IsCyclotomicExtension.Rat.galEquivZMod p K τ)⁻¹
        have hP'_eq : P' = σ b⁻¹ • 𝔮 := by
          rw [inv_inv]; simp only [σ, b, MulEquiv.symm_apply_apply]; exact hτ.symm
        have hLHS : (normalizedFactors (Ideal.span {J})).count P' =
            ∑ i ∈ Finset.range f, ((q ^ i * ((b.val.val * r) % p)) % p + (q ^ i * ((b.val.val * s) % p)) % p) / p := by
          change pval P' J = _
          rw [hP'_eq]
          let e := RingOfIntegers.mapRingEquiv (σ b).toRingEquiv
          have hmap_symm : σ b⁻¹ • 𝔮 = 𝔮.map e.symm.toRingHom := by
            have : (σ b⁻¹ : Gal(K/ℚ)) = (σ b)⁻¹ := map_inv _ _
            rw [this]; rfl
          rw [hmap_symm, pval_map_ringEquiv e 𝔮 hJ_ne0]
          change pval 𝔮 ((σ b) • J) = _
          rw [hσ_smul_J b]
          have hbr_ne : (b.val.val * r) % p ≠ 0 := by
            intro h0
            rcases hp.out.dvd_mul.mp (Nat.dvd_of_mod_eq_zero h0) with h1 | h2
            · exact Units.ne_zero b (by rw [← ZMod.natCast_zmod_val b.val, ZMod.natCast_eq_zero_iff]; exact h1)
            · have := Nat.le_of_dvd hr0 h2; omega
          have hbs_ne : (b.val.val * s) % p ≠ 0 := by
            intro h0
            rcases hp.out.dvd_mul.mp (Nat.dvd_of_mod_eq_zero h0) with h1 | h2
            · exact Units.ne_zero b (by rw [← ZMod.natCast_zmod_val b.val, ZMod.natCast_eq_zero_iff]; exact h1)
            · have := Nat.le_of_dvd hs0 h2; omega
          have hbrs_ne : (b.val.val * r) % p + (b.val.val * s) % p ≠ p := by
            intro heq
            have h0 : p ∣ b.val.val * (r + s) := by
              rw [mul_add, Nat.dvd_iff_mod_eq_zero, Nat.add_mod, heq, Nat.mod_self]
            rcases hp.out.dvd_mul.mp h0 with h1 | h2
            · exact Units.ne_zero b (by rw [← ZMod.natCast_zmod_val b.val, ZMod.natCast_eq_zero_iff]; exact h1)
            · obtain ⟨k, hk⟩ := h2
              have hk1 : k = 1 := by nlinarith
              subst hk1; omega
          exact pval_jacobiSum_eq hf_pos hp_dvd_qf1 𝔮 h𝔮0 hnp hq_mem he_eq hFcard eF χ hχ_mk hχ_pow
            _ _ (Nat.pos_of_ne_zero hbr_ne) (Nat.mod_lt _ hp.out.pos)
            (Nat.pos_of_ne_zero hbs_ne) (Nat.mod_lt _ hp.out.pos) hbrs_ne
        rw [hLHS]
        have hstab := IsCyclotomicExtension.Rat.galEquivZMod_stabilizer p K q 𝔮 hcop
        let qU : (ZMod p)ˣ := ZMod.unitOfCoprime q hcop
        have hqU_ord : orderOf qU = f := by
          rw [hf_eq]; exact (orderOf_injective _ Units.coeHom_injective qU).symm
        have hiff_eq : ∀ a : (ZMod p)ˣ, σ a⁻¹ • 𝔮 = P' ↔ ∃ i < f, a = b * qU ^ i := by
          intro a
          rw [hP'_eq]
          have h1 : σ a⁻¹ • 𝔮 = σ b⁻¹ • 𝔮 ↔ σ (b * a⁻¹) ∈ MulAction.stabilizer Gal(K/ℚ) 𝔮 := by
            rw [MulAction.mem_stabilizer_iff]
            have hσmul : σ (b * a⁻¹) = σ b * σ a⁻¹ := map_mul _ _ _
            rw [hσmul, mul_smul]
            constructor
            · intro h; rw [h, ← mul_smul, ← map_mul, mul_inv_cancel, map_one, one_smul]
            · intro h
              calc σ a⁻¹ • 𝔮 = (σ b⁻¹ * σ b) • (σ a⁻¹ • 𝔮) := by
                    rw [← map_mul, inv_mul_cancel, map_one, one_smul]
                _ = σ b⁻¹ • (σ b • σ a⁻¹ • 𝔮) := mul_smul _ _ _
                _ = σ b⁻¹ • 𝔮 := by rw [h]
          rw [h1]
          have h2 : σ (b * a⁻¹) ∈ MulAction.stabilizer Gal(K/ℚ) 𝔮 ↔
              b * a⁻¹ ∈ Subgroup.zpowers qU := by
            have hmem := SetLike.ext_iff.mp hstab (b * a⁻¹)
            rw [← hmem, MulEquiv.coe_mapSubgroup, Subgroup.mem_map]
            constructor
            · intro h; exact ⟨σ (b * a⁻¹), h, MulEquiv.apply_symm_apply _ _⟩
            · rintro ⟨g, hg, hge⟩
              have : σ (b * a⁻¹) = g := by rw [← hge]; exact MulEquiv.symm_apply_apply _ _
              rwa [this]
          rw [h2]
          constructor
          · intro hmem
            have hinv : a * b⁻¹ ∈ Subgroup.zpowers qU := by
              have := Subgroup.inv_mem _ hmem; simpa [mul_inv_rev] using this
            rw [Subgroup.mem_zpowers_iff] at hinv
            obtain ⟨k, hk⟩ := hinv
            let i := (k % (f : ℤ)).toNat
            have hi_lt : i < f := by
              have h1 := Int.emod_nonneg k (Int.natCast_ne_zero.mpr hf_pos.ne')
              have h2 := Int.emod_lt_of_pos k (Int.natCast_pos.mpr hf_pos)
              omega
            have hki : qU ^ k = qU ^ i := by
              have hi_eq : (i : ℤ) = k % (f : ℤ) :=
                Int.toNat_of_nonneg (Int.emod_nonneg k (Int.natCast_ne_zero.mpr hf_pos.ne'))
              rw [← zpow_natCast, hi_eq]
              have hdiv : (f : ℤ) * (k / (f : ℤ)) + k % (f : ℤ) = k := Int.mul_ediv_add_emod k (f : ℤ)
              conv_lhs => rw [← hdiv, zpow_add, zpow_mul, zpow_natCast, ← hqU_ord, pow_orderOf_eq_one,
                one_zpow, one_mul, hqU_ord]
            refine ⟨i, hi_lt, ?_⟩
            rw [hki] at hk
            calc a = (a * b⁻¹) * b := by group
              _ = qU ^ i * b := by rw [← hk]
              _ = b * qU ^ i := mul_comm _ _
          · rintro ⟨i, -, rfl⟩
            have : b * (b * qU ^ i)⁻¹ = qU ^ (-(i : ℤ)) := by
              rw [mul_inv_rev, ← mul_assoc, mul_comm b (qU ^ i)⁻¹, mul_assoc, mul_inv_cancel,
                mul_one, zpow_neg, zpow_natCast]
            rw [this]
            exact Subgroup.zpow_mem _ (Subgroup.mem_zpowers qU) _
        rw [← Finset.sum_filter]
        refine Finset.sum_bij (fun i _ => b * qU ^ i) ?_ ?_ ?_ ?_
        · intro i hi
          rw [Finset.mem_filter]
          exact ⟨Finset.mem_univ _, (hiff_eq _).mpr ⟨i, Finset.mem_range.mp hi, rfl⟩⟩
        · intro i₁ hi₁ i₂ hi₂ heq
          have hpow : qU ^ i₁ = qU ^ i₂ := mul_left_cancel heq
          have hmod : i₁ % f = i₂ % f := by
            have := pow_inj_mod.mp hpow
            rw [hqU_ord] at this; exact this
          rw [Finset.mem_range] at hi₁ hi₂
          rwa [Nat.mod_eq_of_lt hi₁, Nat.mod_eq_of_lt hi₂] at hmod
        · intro a ha
          rw [Finset.mem_filter] at ha
          obtain ⟨i, hi, rfl⟩ := (hiff_eq a).mp ha.2
          exact ⟨i, Finset.mem_range.mpr hi, rfl⟩
        · intro i _
          have hval_eq : (b * qU ^ i).val.val % p = (q ^ i * b.val.val) % p := by
            have hz : ((b * qU ^ i).val : ZMod p) = ((q ^ i * b.val.val : ℕ) : ZMod p) := by
              rw [Units.val_mul, Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime, mul_comm,
                Nat.cast_mul, Nat.cast_pow, ZMod.natCast_zmod_val]
            have := congrArg ZMod.val hz
            rw [ZMod.val_natCast] at this
            rw [← this, Nat.mod_eq_of_lt (ZMod.val_lt _)]
          have hm1 : (q ^ i * ((b.val.val * r) % p)) % p = (r * (b * qU ^ i).val.val) % p := by
            rw [Nat.mul_mod r, hval_eq, ← Nat.mul_mod, Nat.mul_mod (q ^ i), Nat.mod_mod,
              ← Nat.mul_mod]; ring_nf
          have hm2 : (q ^ i * ((b.val.val * s) % p)) % p = (s * (b * qU ^ i).val.val) % p := by
            rw [Nat.mul_mod s, hval_eq, ← Nat.mul_mod, Nat.mul_mod (q ^ i), Nat.mod_mod,
              ← Nat.mul_mod]; ring_nf
          rw [hm1, hm2]
      · have hLHS0 : (normalizedFactors (Ideal.span {J})).count P' = 0 := by
          change pval P' J = 0
          have hq0 : pval P' (q ^ f : 𝓞 K) = 0 := by
            rw [pval_pow (Nat.cast_ne_zero.mpr hq.out.ne_zero), pval_eq_zero_of_not_mem hP'_over, mul_zero]
          have hJ'_ne : jacobiSum (χ ^ r) (χ ^ s) ≠ 0 := by
            intro h0; rw [h0, mul_zero] at hJ_mul
            exact (pow_ne_zero f (Nat.cast_ne_zero.mpr hq.out.ne_zero)) hJ_mul.symm
          have := congrArg (pval P') hJ_mul
          rw [pval_mul hJ_ne0 hJ'_ne, hq0] at this; omega
        rw [hLHS0]; symm
        refine Finset.sum_eq_zero fun a _ => ?_
        rw [if_neg]; intro heq; apply hP'_over
        rw [← heq, smul_ideal_eq_map]
        have : (q : 𝓞 K) = (RingOfIntegers.mapRingEquiv (σ a⁻¹).toRingEquiv) (q : 𝓞 K) :=
          (map_natCast _ q).symm
        rw [this]; exact Ideal.mem_map_of_mem _ hq_mem
    · have h1 : (normalizedFactors (Ideal.span {J})).count P' = 0 := by
        rw [Multiset.count_eq_zero]; intro hm
        have hp := prime_of_normalized_factor P' hm
        exact hP'_ok ⟨Ideal.isPrime_of_prime hp, hp.ne_zero⟩
      have h2 : (normalizedFactors RHS).count P' = 0 := by
        rw [Multiset.count_eq_zero]; intro hm
        have hp := prime_of_normalized_factor P' hm
        exact hP'_ok ⟨Ideal.isPrime_of_prime hp, hp.ne_zero⟩
      rw [h1, h2]
  exact ⟨J, hspan_eq.symm⟩

/-- Stickelberger's theorem on a prime ideal `𝔮` not dividing `p` in `CyclotomicField p ℚ`. -/
theorem stickelberger_prime (p : ℕ) [hp : Fact p.Prime]
    (𝔮 : Ideal (𝓞 (CyclotomicField p ℚ))) [h𝔮p : 𝔮.IsPrime] (h𝔮0 : 𝔮 ≠ ⊥)
    (hnp : (p : 𝓞 (CyclotomicField p ℚ)) ∉ 𝔮)
    (r s : ℕ) (hr0 : 0 < r) (hrp : r < p) (hs0 : 0 < s) (hsp : s < p) (hrs : r + s ≠ p) :
    Submodule.IsPrincipal
      (∏ a : (ZMod p)ˣ,
        (((IsCyclotomicExtension.Rat.galEquivZMod p (CyclotomicField p ℚ)).symm a⁻¹) • 𝔮) ^
          (((r * a.val.val) % p + (s * a.val.val) % p) / p)) := by
  classical
  set K := CyclotomicField p ℚ
  haveI : 𝔮.IsMaximal := h𝔮p.isMaximal h𝔮0
  let q_id : Ideal ℤ := Ideal.under ℤ 𝔮
  have hq_prime_id : q_id.IsPrime := inferInstance
  have hq_ne0 : q_id ≠ ⊥ := Ideal.under_ne_bot (A := ℤ) h𝔮0
  obtain ⟨qz, hqz_gen⟩ := IsPrincipalIdealRing.principal q_id
  have hqz_ne0 : qz ≠ 0 := fun h0 => hq_ne0 (by
    rw [hqz_gen, h0]; exact Ideal.span_singleton_eq_bot.mpr rfl)
  set q : ℕ := qz.natAbs
  have hqz_span : q_id = Ideal.span {(q : ℤ)} := by
    rw [hqz_gen, Ideal.span_singleton_eq_span_singleton]
    exact Int.associated_natAbs qz
  have hq_prime : Nat.Prime q := by
    have hpz : Prime (q : ℤ) := by
      rw [← Ideal.span_singleton_prime (Int.natCast_ne_zero.mpr (Int.natAbs_ne_zero.mpr hqz_ne0)),
        ← hqz_span]
      exact hq_prime_id
    exact Nat.prime_iff_prime_int.mpr hpz
  haveI : Fact q.Prime := ⟨hq_prime⟩
  haveI : 𝔮.LiesOver (Ideal.span {(q : ℤ)}) := ⟨hqz_span.symm⟩
  have hq_mem : (q : 𝓞 K) ∈ 𝔮 := by
    have : (q : ℤ) ∈ q_id := by rw [hqz_span]; exact Ideal.subset_span rfl
    simpa [q_id, Ideal.mem_comap] using this
  have hqp : ¬ q ∣ p := fun hd => by
    have hqp_eq : q = p := (Nat.prime_dvd_prime_iff_eq hq_prime hp.out).mp hd
    exact hnp (by simpa [hqp_eq] using hq_mem)
  have hcop : q.Coprime p := hq_prime.coprime_iff_not_dvd.mpr hqp
  set f := Ideal.inertiaDeg 𝔮 ℤ
  have hf_eq : f = orderOf (q : ZMod p) :=
    IsCyclotomicExtension.Rat.inertiaDeg_eq_of_not_dvd q K 𝔮 hqp
  have hf_pos : 0 < f := by
    rw [hf_eq]
    refine orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ?_)
    have hq_ne : (q : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]; intro hd
      exact hqp ((Nat.prime_dvd_prime_iff_eq hp.out hq_prime).mp hd ▸ dvd_refl _)
    exact ⟨p - 1, by have := hp.out.two_le; omega, ZMod.pow_card_sub_one_eq_one hq_ne⟩
  have he_eq : Ideal.ramificationIdx 𝔮 ℤ = 1 :=
    IsCyclotomicExtension.Rat.ramificationIdx_eq_of_not_dvd q K 𝔮 hqp
  have hp_dvd_qf1 : p ∣ q ^ f - 1 := by
    have h1 : (q : ZMod p) ^ f = 1 := by rw [hf_eq]; exact pow_orderOf_eq_one _
    have hqf1 : 1 ≤ q ^ f := Nat.one_le_pow f q hq_prime.pos
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hqf1, Nat.cast_pow, Nat.cast_one, h1, sub_self]
  letI : Field (𝓞 K ⧸ 𝔮) := Ideal.Quotient.field 𝔮
  haveI : Finite (𝓞 K ⧸ 𝔮) := Ring.HasFiniteQuotients.finiteQuotient h𝔮0
  letI : Fintype (𝓞 K ⧸ 𝔮) := Fintype.ofFinite (𝓞 K ⧸ 𝔮)
  have hFcard : Fintype.card (𝓞 K ⧸ 𝔮) = q ^ f := by
    haveI : (Ideal.span {(q : ℤ)}).IsMaximal :=
      PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.mp hq_prime).irreducible
    rw [← Nat.card_eq_fintype_card, ← Submodule.cardQuot_apply, ← Ideal.absNorm_apply,
      Ideal.absNorm_eq_pow_inertiaDeg (p := (q : ℤ)) 𝔮 (Nat.prime_iff_prime_int.mp hq_prime),
      Ideal.inertiaDeg'_eq_inertiaDeg]
    simp [f]
  have hqF0 : (q : 𝓞 K ⧸ 𝔮) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hq_mem
  haveI : CharP (𝓞 K ⧸ 𝔮) q := ringChar.of_eq (CharP.ringChar_of_prime_eq_zero hq_prime hqF0)
  exact stickelberger_prime_aux hf_pos hf_eq hcop hp_dvd_qf1 𝔮 h𝔮0 hnp hq_mem he_eq hFcard
    (RingEquiv.refl _) r s hr0 hrp hs0 hsp hrs

/-- Action of `Gal(K/ℚ)` on `ClassGroup (𝓞 K)` via `ClassGroup.mulEquiv`. -/
noncomputable def galAct {K : Type*} [Field K] [NumberField K] (σ : Gal(K/ℚ)) :
    ClassGroup (𝓞 K) ≃* ClassGroup (𝓞 K) :=
  ClassGroup.mulEquiv (RingOfIntegers.mapRingEquiv σ.toRingEquiv)

lemma galAct_mk0 {K : Type*} [Field K] [NumberField K] (σ : Gal(K/ℚ))
    (I : Ideal (𝓞 K)) (hI : I ∈ (Ideal (𝓞 K))⁰)
    (hI' : σ • I ∈ (Ideal (𝓞 K))⁰) :
    galAct σ (ClassGroup.mk0 ⟨I, hI⟩) = ClassGroup.mk0 ⟨σ • I, hI'⟩ := by
  let g : 𝓞 K ≃+* 𝓞 K := RingOfIntegers.mapRingEquiv σ.toRingEquiv
  let L := FractionRing (𝓞 K)
  apply (ClassGroup.equiv L).injective
  simp only [galAct, ClassGroup.mulEquiv, MulEquiv.trans_apply, ClassGroup.equiv_mk0]
  rw [MulEquiv.apply_symm_apply]
  change QuotientGroup.mk _ = QuotientGroup.mk _
  congr 1
  apply Units.ext
  apply FractionalIdeal.ext_iff.mpr
  intro x
  have hv := SetLike.ext_iff.mp (FractionalIdeal.ringEquivOfRingEquiv_apply_val L L g (I : FractionalIdeal (𝓞 K)⁰ L)) x
  refine hv.trans ?_
  rw [FractionalIdeal.coe_mk0, Submodule.mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩
    change y ∈ (I : FractionalIdeal (𝓞 K)⁰ L) at hy
    rw [FractionalIdeal.mem_coeIdeal] at hy
    obtain ⟨a, ha, rfl⟩ := hy
    rw [FractionalIdeal.mem_coeIdeal]
    refine ⟨g a, Ideal.mem_map_of_mem g.toRingHom ha, ?_⟩
    exact (IsFractionRing.ringEquivOfRingEquiv_algebraMap g a).symm
  · intro hx
    rw [FractionalIdeal.mem_coeIdeal] at hx
    obtain ⟨b, hb, rfl⟩ := hx
    change b ∈ I.map g.toRingHom at hb
    rw [Ideal.mem_map_iff_of_surjective g.toRingHom g.surjective] at hb
    obtain ⟨a, ha, rfl⟩ := hb
    refine ⟨algebraMap (𝓞 K) L a, ?_, ?_⟩
    · change algebraMap (𝓞 K) L a ∈ (I : FractionalIdeal (𝓞 K)⁰ L)
      rw [FractionalIdeal.mem_coeIdeal]; exact ⟨a, ha, rfl⟩
    · exact IsFractionRing.ringEquivOfRingEquiv_algebraMap g a

/-- Stickelberger's theorem on the entire `ClassGroup (𝓞 (CyclotomicField p ℚ))`. -/
theorem stickelberger_classGroup (p : ℕ) [hp : Fact p.Prime]
    (r s : ℕ) (hr0 : 0 < r) (hrp : r < p) (hs0 : 0 < s) (hsp : s < p) (hrs : r + s ≠ p)
    (y : ClassGroup (𝓞 (CyclotomicField p ℚ))) :
    (∏ a : (ZMod p)ˣ,
      galAct ((IsCyclotomicExtension.Rat.galEquivZMod p (CyclotomicField p ℚ)).symm a⁻¹) y ^
        (((r * a.val.val) % p + (s * a.val.val) % p) / p)) = 1 := by
  classical
  set K := CyclotomicField p ℚ
  let σ : (ZMod p)ˣ → Gal(K/ℚ) := (IsCyclotomicExtension.Rat.galEquivZMod p K).symm
  let e : (ZMod p)ˣ → ℕ := fun a => ((r * a.val.val) % p + (s * a.val.val) % p) / p
  let Φ : ClassGroup (𝓞 K) →* ClassGroup (𝓞 K) :=
    { toFun := fun z => ∏ a : (ZMod p)ˣ, galAct (σ a⁻¹) z ^ e a
      map_one' := by simp
      map_mul' := fun z₁ z₂ => by simp [Finset.prod_mul_distrib, mul_pow] }
  change Φ y = 1
  obtain ⟨⟨I, hI⟩, rfl⟩ := ClassGroup.mk0_surjective y
  have hI0 : I ≠ ⊥ := mem_nonZeroDivisors_iff_ne_zero.mp hI
  have hfac := associated_iff_eq.mp (prod_normalizedFactors hI0)
  have hmem_ne : ∀ P ∈ normalizedFactors I, P ≠ ⊥ :=
    fun P hP => (prime_of_normalized_factor P hP).ne_zero
  have hprime : ∀ P : Ideal (𝓞 K), P.IsPrime → (hP0 : P ≠ ⊥) →
      Φ (ClassGroup.mk0 ⟨P, mem_nonZeroDivisors_iff_ne_zero.mpr hP0⟩) = 1 := by
    intro P hPp hP0
    haveI : P.IsPrime := hPp
    by_cases hpin : (p : 𝓞 K) ∈ P
    · have hunder : Ideal.under ℤ P = Ideal.span {(p : ℤ)} := by
        have hle : Ideal.span {(p : ℤ)} ≤ Ideal.under ℤ P :=
          Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (by simpa [Ideal.mem_comap] using hpin))
        have hpm : (Ideal.span {(p : ℤ)}).IsMaximal :=
          PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.mp hp.out).irreducible
        exact (hpm.eq_of_le (inferInstance : (Ideal.under ℤ P).IsPrime).ne_top hle).symm
      haveI : P.LiesOver (Ideal.span {(p : ℤ)}) := ⟨hunder.symm⟩
      have hPeq := IsCyclotomicExtension.Rat.eq_span_zeta_sub_one_of_liesOver' p K
        (IsCyclotomicExtension.zeta_spec p ℚ K) P
      have h1 : ClassGroup.mk0 ⟨P, mem_nonZeroDivisors_iff_ne_zero.mpr hP0⟩ = 1 :=
        (ClassGroup.mk0_eq_one_iff _).mpr ⟨_, hPeq⟩
      rw [h1, map_one]
    · have hprinc := stickelberger_prime p P hP0 hpin r s hr0 hrp hs0 hsp hrs
      have hσ_ne : ∀ a : (ZMod p)ˣ, σ a⁻¹ • P ∈ (Ideal (𝓞 K))⁰ := fun a => by
        rw [mem_nonZeroDivisors_iff_ne_zero]; intro hbot; apply hP0
        have : σ a • (σ a⁻¹ • P) = P := by rw [← mul_smul, ← map_mul, mul_inv_cancel, map_one, one_smul]
        rw [← this, hbot, smul_ideal_eq_map, Ideal.zero_eq_bot, Ideal.map_bot]
      have hprod_ne : (∏ a : (ZMod p)ˣ, (σ a⁻¹ • P) ^ e a) ∈ (Ideal (𝓞 K))⁰ := by
        rw [mem_nonZeroDivisors_iff_ne_zero]
        exact Finset.prod_ne_zero_iff.mpr fun a _ => pow_ne_zero _ (mem_nonZeroDivisors_iff_ne_zero.mp (hσ_ne a))
      have heq_mk0 : Φ (ClassGroup.mk0 ⟨P, mem_nonZeroDivisors_iff_ne_zero.mpr hP0⟩) =
          ClassGroup.mk0 ⟨∏ a : (ZMod p)ˣ, (σ a⁻¹ • P) ^ e a, hprod_ne⟩ := by
        change (∏ a : (ZMod p)ˣ, galAct (σ a⁻¹) (ClassGroup.mk0 ⟨P, _⟩) ^ e a) = _
        have hterm : ∀ a : (ZMod p)ˣ,
            galAct (σ a⁻¹) (ClassGroup.mk0 ⟨P, mem_nonZeroDivisors_iff_ne_zero.mpr hP0⟩) ^ e a =
            ClassGroup.mk0 ⟨(σ a⁻¹ • P) ^ e a, by
              rw [mem_nonZeroDivisors_iff_ne_zero]
              exact pow_ne_zero _ (mem_nonZeroDivisors_iff_ne_zero.mp (hσ_ne a))⟩ := by
          intro a; rw [galAct_mk0 (σ a⁻¹) P _ (hσ_ne a), ← map_pow]; rfl
        simp_rw [hterm, ← map_prod]
        congr 1; apply Subtype.ext; simp [Submonoid.coe_finset_prod]
      rw [heq_mk0]
      exact (ClassGroup.mk0_eq_one_iff _).mpr hprinc
  have hind : ∀ (S : Multiset (Ideal (𝓞 K))) (hS : ∀ P ∈ S, P.IsPrime ∧ P ≠ ⊥),
      Φ (ClassGroup.mk0 ⟨S.prod, mem_nonZeroDivisors_iff_ne_zero.mpr (fun h0 =>
        (hS ⊥ (Multiset.prod_eq_zero_iff.mp h0)).2 rfl)⟩) = 1 := by
    intro S
    induction S using Multiset.induction with
    | empty =>
      intro _
      have h1 : ClassGroup.mk0 ⟨(0 : Multiset (Ideal (𝓞 K))).prod, by simp⟩ = 1 := by
        rw [ClassGroup.mk0_eq_one_iff]; exact ⟨1, by simp [Ideal.one_eq_top]⟩
      rw [h1, map_one]
    | cons P S ih =>
      intro hS
      obtain ⟨hPp, hP0⟩ := hS P (Multiset.mem_cons_self P S)
      have hS' : ∀ Q ∈ S, Q.IsPrime ∧ Q ≠ ⊥ := fun Q hQ => hS Q (Multiset.mem_cons_of_mem hQ)
      have hS0 : S.prod ≠ ⊥ := fun h0 => (hS' ⊥ (Multiset.prod_eq_zero_iff.mp h0)).2 rfl
      have hmul : (⟨(P ::ₘ S).prod, mem_nonZeroDivisors_iff_ne_zero.mpr (fun h0 =>
          (hS ⊥ (Multiset.prod_eq_zero_iff.mp h0)).2 rfl)⟩ : (Ideal (𝓞 K))⁰) =
          ⟨P, mem_nonZeroDivisors_iff_ne_zero.mpr hP0⟩ * ⟨S.prod, mem_nonZeroDivisors_iff_ne_zero.mpr hS0⟩ :=
        Subtype.ext (Multiset.prod_cons P S)
      rw [hmul, map_mul, map_mul, hprime P hPp hP0, ih hS', one_mul]
  have hI_eq : (⟨I, hI⟩ : (Ideal (𝓞 K))⁰) =
      ⟨(normalizedFactors I).prod, mem_nonZeroDivisors_iff_ne_zero.mpr (by rw [hfac]; exact hI0)⟩ :=
    Subtype.ext hfac.symm
  rw [hI_eq]
  exact hind (normalizedFactors I) (fun P hP => ⟨Ideal.isPrime_of_prime (prime_of_normalized_factor P hP), hmem_ne P hP⟩)

set_option maxHeartbeats 800000 in
/-- Main theorem: `h^+(Q(ζ_p)) = 1` + finite Stickelberger check implies `p.Coprime (card (ClassGroup (𝓞 K)))`. -/
theorem regular_of_real_pid (p : ℕ) [hp : Fact p.Prime] (ho : p ≠ 2)
    [IsCMField (CyclotomicField p ℚ)]
    (hr : IsPrincipalIdealRing (𝓞 (maximalRealSubfield (CyclotomicField p ℚ))))
    (hstick : ∀ k : ℕ, k < p - 1 → k % 2 = 1 →
      ∃ r s : ℕ, 0 < r ∧ r < p ∧ 0 < s ∧ s < p ∧ r + s ≠ p ∧
        (∑ a ∈ Finset.Ico 1 p, (((r * a) % p + (s * a) % p) / p) * (a ^ (p - 1 - k) % p)) % p ≠ 0) :
    p.Coprime (Fintype.card (ClassGroup (𝓞 (CyclotomicField p ℚ)))) := by
  classical
  set K := CyclotomicField p ℚ
  haveI : IsGalois ℚ K := IsCyclotomicExtension.isGalois {p} ℚ K
  rw [hp.out.coprime_iff_not_dvd]
  intro hdvd
  obtain ⟨x, hx_ord⟩ := exists_prime_orderOf_dvd_card (G := ClassGroup (𝓞 K)) p hdvd
  have hx_pow : x ^ p = 1 := by simpa [hx_ord] using pow_orderOf_eq_one x
  have hx_ne1 : x ≠ 1 := fun h1 => hp.out.ne_one (by rw [← hx_ord, h1, orderOf_one])
  let σ : (ZMod p)ˣ → Gal(K/ℚ) := (IsCyclotomicExtension.Rat.galEquivZMod p K).symm
  have hact_mul : ∀ a b : (ZMod p)ˣ, ∀ z : ClassGroup (𝓞 K),
      galAct (σ (a * b)) z = galAct (σ a) (galAct (σ b) z) := by
    intro a b z
    obtain ⟨⟨I, hI⟩, rfl⟩ := ClassGroup.mk0_surjective z
    have hI0 : I ≠ ⊥ := mem_nonZeroDivisors_iff_ne_zero.mp hI
    have hne : ∀ c : (ZMod p)ˣ, σ c • I ∈ (Ideal (𝓞 K))⁰ := fun c => by
      rw [mem_nonZeroDivisors_iff_ne_zero]; intro hbot; apply hI0
      have : σ c⁻¹ • (σ c • I) = I := by rw [← mul_smul, ← map_mul, inv_mul_cancel, map_one, one_smul]
      rw [← this, hbot, smul_ideal_eq_map, Ideal.zero_eq_bot, Ideal.map_bot]
    have hσab : σ (a * b) = σ a * σ b := map_mul _ _ _
    have hne2 : σ a • (σ b • I) ∈ (Ideal (𝓞 K))⁰ := by
      rw [← mul_smul, ← hσab]; exact hne (a * b)
    rw [galAct_mk0 (σ (a * b)) I hI (hne (a * b)), galAct_mk0 (σ b) I hI (hne b),
      galAct_mk0 (σ a) (σ b • I) (hne b) hne2]
    congr 1; apply Subtype.ext; change σ (a * b) • I = σ a • (σ b • I); rw [hσab, mul_smul]
  have hact_one : ∀ z : ClassGroup (𝓞 K), galAct (σ 1) z = z := by
    intro z
    obtain ⟨⟨I, hI⟩, rfl⟩ := ClassGroup.mk0_surjective z
    have hσ1 : σ 1 = 1 := map_one _
    have hne : σ 1 • I ∈ (Ideal (𝓞 K))⁰ := by rw [hσ1, one_smul]; exact hI
    rw [galAct_mk0 (σ 1) I hI hne]
    congr 1; apply Subtype.ext; change σ 1 • I = I; rw [hσ1, one_smul]
  have hpow_mod : ∀ z : ClassGroup (𝓞 K), z ^ p = 1 → ∀ a b : ℕ, a % p = b % p → z ^ a = z ^ b := by
    intro z hz a b hab
    have h1 : z ^ a = z ^ (a % p) := by
      conv_lhs => rw [← Nat.div_add_mod a p]
      rw [pow_add, pow_mul, hz, one_pow, one_mul]
    have h2 : z ^ b = z ^ (b % p) := by
      conv_lhs => rw [← Nat.div_add_mod b p]
      rw [pow_add, pow_mul, hz, one_pow, one_mul]
    rw [h1, h2, hab]
  let e : ℕ → ClassGroup (𝓞 K) := fun k =>
    ∏ a : (ZMod p)ˣ, galAct (σ a) x ^ ((a⁻¹ ^ k).val.val)
  have he_pow : ∀ k, e k ^ p = 1 := fun k => by
    simp only [e, ← Finset.prod_pow]
    refine Finset.prod_eq_one fun a _ => ?_
    rw [pow_right_comm, ← map_pow, hx_pow, map_one, one_pow]
  have hprod_e : ∏ k ∈ Finset.range (p - 1), e k = x ^ (p - 1) := by
    simp only [e]
    rw [Finset.prod_comm]
    have hterm : ∀ a : (ZMod p)ˣ,
        (∏ k ∈ Finset.range (p - 1), galAct (σ a) x ^ ((a⁻¹ ^ k).val.val)) =
        if a = 1 then x ^ (p - 1) else 1 := by
      intro a
      rw [Finset.prod_pow_eq_pow_sum]
      have haz : galAct (σ a) x ^ p = 1 := by rw [← map_pow, hx_pow, map_one]
      have hsum_cast : ((∑ k ∈ Finset.range (p - 1), (a⁻¹ ^ k).val.val : ℕ) : ZMod p) =
          ∑ k ∈ Finset.range (p - 1), (a⁻¹.val : ZMod p) ^ k := by
        rw [Nat.cast_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [ZMod.natCast_zmod_val, Units.val_pow_eq_pow_val]
      split_ifs with ha1
      · subst ha1
        rw [hact_one]
        simp only [inv_one, one_pow, Units.val_one, ZMod.val_one, Finset.sum_const,
          Finset.card_range, smul_eq_mul, mul_one]
      · have hne1 : (a⁻¹.val : ZMod p) ≠ 1 := fun h => ha1 (inv_eq_one.mp (Units.ext h))
        have hgeom : (∑ k ∈ Finset.range (p - 1), (a⁻¹.val : ZMod p) ^ k) = 0 := by
          have hmul := geom_sum_mul (a⁻¹.val : ZMod p) (p - 1)
          have hpow1 : (a⁻¹.val : ZMod p) ^ (p - 1) = 1 :=
            ZMod.pow_card_sub_one_eq_one (Units.ne_zero a⁻¹)
          rw [hpow1, sub_self] at hmul
          exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hne1)
        rw [hgeom] at hsum_cast
        have hmod0 : (∑ k ∈ Finset.range (p - 1), (a⁻¹ ^ k).val.val) % p = 0 :=
          Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ _).mp hsum_cast)
        rw [hpow_mod _ haz _ 0 (by simpa using hmod0), pow_zero]
    rw [Finset.prod_congr rfl fun a _ => hterm a, Finset.prod_ite_eq']
    simp
  have hex_k : ∃ k < p - 1, e k ≠ 1 := by
    by_contra hall; push Not at hall
    have h1 : ∏ k ∈ Finset.range (p - 1), e k = 1 :=
      Finset.prod_eq_one fun k hk => hall k (Finset.mem_range.mp hk)
    rw [hprod_e] at h1
    have hmul : x ^ (p - 1) * x = 1 := by
      rw [← pow_succ, Nat.sub_add_cancel hp.out.pos, hx_pow]
    rw [h1, one_mul] at hmul; exact hx_ne1 hmul
  obtain ⟨k, hk_lt, hek_ne1⟩ := hex_k
  have heigen : ∀ b : (ZMod p)ˣ, galAct (σ b) (e k) = e k ^ ((b ^ k).val.val) := by
    intro b
    simp only [e, map_prod, map_pow, ← Finset.prod_pow]
    refine Fintype.prod_bijective (fun a : (ZMod p)ˣ => b * a) (Group.mulLeft_bijective b) _ _ fun a => ?_
    rw [← hact_mul, ← pow_mul]
    have haz : galAct (σ (b * a)) x ^ p = 1 := by rw [← map_pow, hx_pow, map_one]
    apply hpow_mod _ haz
    have hmod_eq : ((a⁻¹ ^ k).val : ZMod p) = (((b * a)⁻¹ ^ k).val.val * (b ^ k).val.val : ℕ) := by
      rw [Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ← Units.val_mul, ← mul_pow,
        mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
    have hv := congrArg ZMod.val hmod_eq
    rw [ZMod.val_natCast] at hv
    rw [← hv, Nat.mod_eq_of_lt (ZMod.val_lt _)]
  by_cases hkeven : k % 2 = 0
  · have hfix : galAct (σ (-1)) (e k) = e k := by
      rw [heigen (-1)]
      have hneg1 : ((-1 : (ZMod p)ˣ) ^ k) = 1 := by
        obtain ⟨m, hm⟩ := Nat.dvd_of_mod_eq_zero hkeven
        rw [hm, pow_mul, neg_one_sq, one_pow]
      rw [hneg1, Units.val_one, ZMod.val_one, pow_one]
    have hσ_neg1 : ∀ z : K, σ (-1) z = IsCMField.complexConj K z := by
      let hζ := IsCyclotomicExtension.zeta_spec p ℚ K
      let ζ := IsCyclotomicExtension.zeta p ℚ K
      have hconj_ζ : IsCMField.complexConj K ζ = ζ⁻¹ := by
        let ζO : 𝓞 K := hζ.toInteger
        have hζi_eq : ζ⁻¹ = ζ ^ (p - 1) := by
          have hmul : ζ ^ (p - 1) * ζ = 1 := by
            rw [← pow_succ, Nat.sub_add_cancel hp.out.pos, hζ.pow_eq_one]
          exact inv_eq_of_mul_eq_one_left hmul
        let u : (𝓞 K)ˣ :=
          { val := ζO
            inv := ζO ^ (p - 1)
            val_inv := by
              rw [← pow_succ', Nat.sub_add_cancel hp.out.pos]
              exact hζ.toInteger_isPrimitiveRoot.pow_eq_one
            inv_val := by
              rw [← pow_succ, Nat.sub_add_cancel hp.out.pos]
              exact hζ.toInteger_isPrimitiveRoot.pow_eq_one }
        have htor : u ∈ NumberField.Units.torsion K := by
          change u ∈ CommGroup.torsion (𝓞 K)ˣ
          rw [CommGroup.mem_torsion, isOfFinOrder_iff_pow_eq_one]
          refine ⟨p, hp.out.pos, Units.ext ?_⟩
          exact hζ.toInteger_isPrimitiveRoot.pow_eq_one
        have hc := IsCMField.complexConj_torsion K ⟨u, htor⟩
        exact hc
      have hσ_ζ : σ (-1) ζ = ζ⁻¹ := by
        have h1 := IsCyclotomicExtension.Rat.galEquivZMod_apply_of_pow_eq p K (σ (-1)) hζ.pow_eq_one
        rw [MulEquiv.apply_symm_apply] at h1
        have hval : ((-1 : (ZMod p)ˣ).val.val) = p - 1 := by
          rw [Units.val_neg, Units.val_one]
          have hneg : (-1 : ZMod p) = ((p - 1 : ℕ) : ZMod p) := by
            rw [Nat.cast_sub hp.out.pos, ZMod.natCast_self, Nat.cast_one, zero_sub]
          rw [hneg, ZMod.val_natCast, Nat.mod_eq_of_lt (by have := hp.out.two_le; omega)]
        rw [hval] at h1
        change σ (-1) ζ = ζ⁻¹
        rw [h1]
        have hmul : ζ ^ (p - 1) * ζ = 1 := by
          rw [← pow_succ, Nat.sub_add_cancel hp.out.pos, hζ.pow_eq_one]
        exact (inv_eq_of_mul_eq_one_left hmul).symm
      let f1 : K →ₐ[ℚ] K := (σ (-1)).toAlgHom
      let f2 : K →ₐ[ℚ] K := (IsCMField.complexConj K).toAlgHom.restrictScalars ℚ
      have heq : f1 = f2 := by
        apply AlgHom.ext_of_adjoin_eq_top (s := {ζ})
        · exact IsCyclotomicExtension.adjoin_primitive_root_eq_top hζ
        · intro z hz
          rw [Set.mem_singleton_iff] at hz; subst hz
          exact hσ_ζ.trans hconj_ζ.symm
      intro z; exact AlgHom.congr_fun heq z
    have hmul_conj : ∀ y : ClassGroup (𝓞 K), y * galAct (σ (-1)) y = 1 := by
      let Φ : ClassGroup (𝓞 K) →* ClassGroup (𝓞 K) :=
        { toFun := fun z => z * galAct (σ (-1)) z
          map_one' := by simp
          map_mul' := fun z₁ z₂ => by simp [map_mul, mul_mul_mul_comm] }
      intro y
      change Φ y = 1
      obtain ⟨⟨I, hI⟩, rfl⟩ := ClassGroup.mk0_surjective y
      have hI0 : I ≠ ⊥ := mem_nonZeroDivisors_iff_ne_zero.mp hI
      have hfac := associated_iff_eq.mp (prod_normalizedFactors hI0)
      have hmem_ne : ∀ P ∈ normalizedFactors I, P ≠ ⊥ :=
        fun P hP => (prime_of_normalized_factor P hP).ne_zero
      have hprime : ∀ P : Ideal (𝓞 K), P.IsPrime → (hP0 : P ≠ ⊥) →
          Φ (ClassGroup.mk0 ⟨P, mem_nonZeroDivisors_iff_ne_zero.mpr hP0⟩) = 1 := by
        intro P hPp hP0
        haveI : P.IsPrime := hPp
        let F := maximalRealSubfield K
        let pF : Ideal (𝓞 F) := Ideal.under (𝓞 F) P
        have hpF_prime : pF.IsPrime := inferInstance
        have hpF0 : pF ≠ ⊥ := Ideal.under_ne_bot (A := 𝓞 F) hP0
        haveI : pF.IsMaximal := hpF_prime.isMaximal hpF0
        haveI : P.LiesOver pF := ⟨rfl⟩
        have hmap_eq := Ideal.map_algebraMap_eq_finsetProd_pow (S := 𝓞 F) (R := 𝓞 K) hpF0
        obtain ⟨α, hα⟩ := hr.principal pF
        have hmap_princ : Submodule.IsPrincipal (pF.map (algebraMap (𝓞 F) (𝓞 K))) := by
          rw [hα, Ideal.map_span, Set.image_singleton]; exact ⟨algebraMap (𝓞 F) (𝓞 K) α, rfl⟩
        have hfin : Module.finrank F K = 2 := Algebra.IsQuadraticExtension.finrank_eq_two F K
        haveI : IsGalois F K := IsGalois.tower_top_of_isGalois ℚ F K
        have hcard_prod := Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn pF (𝓞 K) (Gal(K/F))
        rw [IsGalois.card_aut_eq_finrank F K, hfin] at hcard_prod
        have hram_eq : ∀ Q ∈ pF.primesOver (𝓞 K), Q.ramificationIdx (𝓞 F) = pF.ramificationIdxIn (𝓞 K) := by
          intro Q hQ
          haveI : Q.IsPrime := hQ.1
          haveI : Q.LiesOver pF := hQ.2
          exact (Ideal.ramificationIdxIn_eq_ramificationIdx pF Q (Gal(K/F))).symm
        have hP_in : P ∈ pF.primesOver (𝓞 K) := ⟨hPp, inferInstance⟩
        have hconj_eq : σ (-1) • P = IsCMField.complexConj K • P := by
          have heq_e : RingOfIntegers.mapRingEquiv (σ (-1)).toRingEquiv =
              RingOfIntegers.mapRingEquiv (IsCMField.complexConj K).toRingEquiv := by
            ext w; exact hσ_neg1 w.1
          change P.map (RingOfIntegers.mapRingEquiv (σ (-1)).toRingEquiv).toRingHom =
            P.map (RingOfIntegers.mapRingEquiv (IsCMField.complexConj K).toRingEquiv).toRingHom
          rw [heq_e]
        have hfin_over : (pF.primesOver (𝓞 K)).Finite := Set.toFinite _
        have hP_prod_princ : Submodule.IsPrincipal (P * (σ (-1) • P)) := by
          have hnc_pos : 0 < (pF.primesOver (𝓞 K)).ncard :=
            (Set.ncard_pos hfin_over).mpr ⟨P, hP_in⟩
          have he_pos : 0 < pF.ramificationIdxIn (𝓞 K) :=
            Nat.pos_of_ne_zero (Ideal.ramificationIdxIn_ne_zero (G := Gal(K/F)) (p := pF) (B := 𝓞 K))
          have hf_pos : 0 < pF.inertiaDegIn (𝓞 K) :=
            Nat.pos_of_ne_zero (Ideal.inertiaDegIn_ne_zero (G := Gal(K/F)) (p := pF) (B := 𝓞 K))
          have hconj_in : σ (-1) • P ∈ pF.primesOver (𝓞 K) := by
            let e : 𝓞 K ≃+* 𝓞 K := RingOfIntegers.mapRingEquiv (σ (-1)).toRingEquiv
            have hsmulP : σ (-1) • P = Ideal.map (e : 𝓞 K →+* 𝓞 K) P := by
              rw [smul_ideal_eq_map]; rfl
            have h1 : (σ (-1) • P).IsPrime := by
              rw [hsmulP]; exact Ideal.map_isPrime_of_equiv e
            refine ⟨h1, ⟨?_⟩⟩
            ext a
            rw [hsmulP]
            change algebraMap (𝓞 F) (𝓞 K) a ∈ P ↔ algebraMap (𝓞 F) (𝓞 K) a ∈ Ideal.map (e : 𝓞 K →+* 𝓞 K) P
            rw [Ideal.mem_map_iff_of_surjective (e : 𝓞 K →+* 𝓞 K) e.surjective]
            have hfix_a : e (algebraMap (𝓞 F) (𝓞 K) a) = algebraMap (𝓞 F) (𝓞 K) a :=
              Subtype.ext ((hσ_neg1 a.1.1).trans ((IsCMField.complexConj K).commutes a.1))
            exact ⟨fun ha => ⟨algebraMap (𝓞 F) (𝓞 K) a, ha, hfix_a⟩,
              fun ⟨b, hb, hba⟩ => by rwa [← e.injective (hba.trans hfix_a.symm)]⟩
          by_cases hnc1 : (pF.primesOver (𝓞 K)).ncard = 1
          · have hsing : pF.primesOver (𝓞 K) = {P} := by
              rw [Set.ncard_eq_one] at hnc1
              obtain ⟨Q, hQ⟩ := hnc1
              have : P = Q := by rw [hQ] at hP_in; exact hP_in
              rw [hQ, this]
            have hconjP : σ (-1) • P = P := by
              rw [hsing, Set.mem_singleton_iff] at hconj_in; exact hconj_in
            rw [hconjP, ← pow_two]
            have hfin_set : (pF.primesOver (𝓞 K)).toFinset = {P} := by ext Q; simp [hsing]
            rw [hmap_eq, hfin_set, Finset.prod_singleton, hram_eq P hP_in] at hmap_princ
            have he_le : pF.ramificationIdxIn (𝓞 K) ≤ 2 := by
              rw [hnc1, one_mul] at hcard_prod; nlinarith
            have he_cases : pF.ramificationIdxIn (𝓞 K) = 1 ∨ pF.ramificationIdxIn (𝓞 K) = 2 := by omega
            rcases he_cases with he1 | he2
            · rw [he1, pow_one] at hmap_princ
              obtain ⟨β, hβ⟩ := hmap_princ
              exact ⟨β ^ 2, by rw [hβ, Ideal.span_singleton_pow]⟩
            · rw [he2] at hmap_princ; exact hmap_princ
          · have hef_pos : 0 < pF.ramificationIdxIn (𝓞 K) * pF.inertiaDegIn (𝓞 K) :=
              Nat.mul_pos he_pos hf_pos
            have hnc_ge2 : 2 ≤ (pF.primesOver (𝓞 K)).ncard := by omega
            have hnc2 : (pF.primesOver (𝓞 K)).ncard = 2 := by nlinarith
            have he1 : pF.ramificationIdxIn (𝓞 K) = 1 := by
              rw [hnc2] at hcard_prod; nlinarith
            have hP_ne_conj : P ≠ σ (-1) • P := by
              intro heq
              have hsub : pF.primesOver (𝓞 K) ⊆ {P} := by
                intro Q hQ
                haveI : Q.IsPrime := hQ.1
                haveI : Q.LiesOver pF := hQ.2
                obtain ⟨g, hg⟩ := Ideal.exists_smul_eq_of_isGaloisGroup pF P Q (G := Gal(K/F))
                have hg_mem : g ∈ Subgroup.zpowers (IsCMField.complexConj K) := by
                  rw [IsCMField.zpowers_complexConj_eq_top]; trivial
                rw [Subgroup.mem_zpowers_iff] at hg_mem
                obtain ⟨k, rfl⟩ := hg_mem
                have hfixP : IsCMField.complexConj K • P = P := by rw [← hconj_eq, ← heq]
                have hzk : (IsCMField.complexConj K ^ k) • P = P := by
                  have : ∀ n : ℕ, (IsCMField.complexConj K ^ n) • P = P := fun n => by
                    induction n with
                    | zero => simp
                    | succ n ih => rw [pow_succ', mul_smul, ih, hfixP]
                  cases k with
                  | ofNat n => simpa using this n
                  | negSucc n =>
                    have hinv : (IsCMField.complexConj K)⁻¹ = IsCMField.complexConj K := by
                      rw [inv_eq_iff_mul_eq_one]; ext z; exact IsCMField.complexConj_apply_apply K z
                    rw [zpow_negSucc, ← inv_pow, hinv]; exact this (n + 1)
                rw [← hg, hzk]; rfl
              have := Set.ncard_le_ncard hsub (Set.finite_singleton P)
              rw [Set.ncard_singleton, hnc2] at this; omega
            have hpair : pF.primesOver (𝓞 K) = {P, σ (-1) • P} := by
              have hsub : ({P, σ (-1) • P} : Set (Ideal (𝓞 K))) ⊆ pF.primesOver (𝓞 K) := by
                intro Q hQ; rcases hQ with rfl | rfl <;> assumption
              exact (Set.eq_of_subset_of_ncard_le hsub (by
                rw [hnc2, Set.ncard_pair hP_ne_conj]) hfin_over).symm
            have hfin_set : (pF.primesOver (𝓞 K)).toFinset = {P, σ (-1) • P} := by
              ext Q; simp [hpair]
            rw [hmap_eq, hfin_set, Finset.prod_pair hP_ne_conj,
              hram_eq P hP_in, hram_eq _ hconj_in, he1, pow_one, pow_one] at hmap_princ
            exact hmap_princ
        have hconj_ne : σ (-1) • P ∈ (Ideal (𝓞 K))⁰ := by
          rw [mem_nonZeroDivisors_iff_ne_zero]; intro hbot; apply hP0
          have : σ (-1) • (σ (-1) • P) = P := by
            rw [← mul_smul, ← map_mul, neg_mul_neg, one_mul, map_one, one_smul]
          rw [← this, hbot, smul_ideal_eq_map, Ideal.zero_eq_bot, Ideal.map_bot]
        change ClassGroup.mk0 ⟨P, _⟩ * galAct (σ (-1)) (ClassGroup.mk0 ⟨P, _⟩) = 1
        rw [galAct_mk0 (σ (-1)) P _ hconj_ne, ← map_mul]
        exact (ClassGroup.mk0_eq_one_iff _).mpr hP_prod_princ
      have hind : ∀ (S : Multiset (Ideal (𝓞 K))) (hS : ∀ P ∈ S, P.IsPrime ∧ P ≠ ⊥),
          Φ (ClassGroup.mk0 ⟨S.prod, mem_nonZeroDivisors_iff_ne_zero.mpr (fun h0 =>
            (hS ⊥ (Multiset.prod_eq_zero_iff.mp h0)).2 rfl)⟩) = 1 := by
        intro S
        induction S using Multiset.induction with
        | empty =>
          intro _
          have h1 : ClassGroup.mk0 ⟨(0 : Multiset (Ideal (𝓞 K))).prod, by simp⟩ = 1 := by
            rw [ClassGroup.mk0_eq_one_iff]; exact ⟨1, by simp [Ideal.one_eq_top]⟩
          rw [h1, map_one]
        | cons P S ih =>
          intro hS
          obtain ⟨hPp, hP0⟩ := hS P (Multiset.mem_cons_self P S)
          have hS' : ∀ Q ∈ S, Q.IsPrime ∧ Q ≠ ⊥ := fun Q hQ => hS Q (Multiset.mem_cons_of_mem hQ)
          have hS0 : S.prod ≠ ⊥ := fun h0 => (hS' ⊥ (Multiset.prod_eq_zero_iff.mp h0)).2 rfl
          have hmul : (⟨(P ::ₘ S).prod, mem_nonZeroDivisors_iff_ne_zero.mpr (fun h0 =>
              (hS ⊥ (Multiset.prod_eq_zero_iff.mp h0)).2 rfl)⟩ : (Ideal (𝓞 K))⁰) =
              ⟨P, mem_nonZeroDivisors_iff_ne_zero.mpr hP0⟩ * ⟨S.prod, mem_nonZeroDivisors_iff_ne_zero.mpr hS0⟩ :=
            Subtype.ext (Multiset.prod_cons P S)
          rw [hmul, map_mul, map_mul, hprime P hPp hP0, ih hS', one_mul]
      have hI_eq : (⟨I, hI⟩ : (Ideal (𝓞 K))⁰) =
          ⟨(normalizedFactors I).prod, mem_nonZeroDivisors_iff_ne_zero.mpr (by rw [hfac]; exact hI0)⟩ :=
        Subtype.ext hfac.symm
      rw [hI_eq]
      exact hind (normalizedFactors I) (fun P hP => ⟨Ideal.isPrime_of_prime (prime_of_normalized_factor P hP), hmem_ne P hP⟩)
    have hsq : e k ^ 2 = 1 := by
      have h1 := hmul_conj (e k)
      rw [hfix, ← pow_two] at h1; exact h1
    have hcop2 : Nat.Coprime 2 p :=
      Nat.prime_two.coprime_iff_not_dvd.mpr fun h => ho ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp.out).mp h).symm
    have he1 : e k = 1 := by
      have hd1 : orderOf (e k) ∣ 2 := orderOf_dvd_of_pow_eq_one hsq
      have hd2 : orderOf (e k) ∣ p := orderOf_dvd_of_pow_eq_one (he_pow k)
      exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_one (hcop2.gcd_eq_one ▸ Nat.dvd_gcd hd1 hd2))
    exact hek_ne1 he1
  · have hkodd : k % 2 = 1 := by omega
    obtain ⟨r, s, hr0, hrp, hs0, hsp, hrs, hsum_ne0⟩ := hstick k hk_lt hkodd
    have hst := stickelberger_classGroup p r s hr0 hrp hs0 hsp hrs (e k)
    have hrew : ∀ a : (ZMod p)ˣ,
        galAct (σ a⁻¹) (e k) ^ (((r * a.val.val) % p + (s * a.val.val) % p) / p) =
        e k ^ ((((r * a.val.val) % p + (s * a.val.val) % p) / p) * (a.val.val ^ (p - 1 - k) % p)) := by
      intro a
      rw [heigen a⁻¹, ← pow_mul]
      apply hpow_mod _ (he_pow k)
      rw [mul_comm]
      have hinv_eq : (a⁻¹ ^ k).val = (a.val : ZMod p) ^ (p - 1 - k) := by
        rw [Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val]
        have hmul : (a.val : ZMod p) ^ k * (a.val : ZMod p) ^ (p - 1 - k) = 1 := by
          rw [← pow_add, Nat.add_sub_of_le hk_lt.le]
          exact ZMod.pow_card_sub_one_eq_one (Units.ne_zero a)
        rw [inv_pow]
        exact inv_eq_of_mul_eq_one_right hmul
      have hval : (a⁻¹ ^ k).val.val = (a.val.val ^ (p - 1 - k)) % p := by
        rw [hinv_eq]
        have : ((a.val.val ^ (p - 1 - k) : ℕ) : ZMod p) = (a.val : ZMod p) ^ (p - 1 - k) := by
          rw [Nat.cast_pow, ZMod.natCast_zmod_val]
        rw [← this, ZMod.val_natCast]
      rw [hval]
    change (∏ a : (ZMod p)ˣ,
      galAct (σ a⁻¹) (e k) ^ (((r * a.val.val) % p + (s * a.val.val) % p) / p)) = 1 at hst
    simp_rw [hrew] at hst
    rw [Finset.prod_pow_eq_pow_sum] at hst
    have hsum_eq : (∑ a : (ZMod p)ˣ,
        (((r * a.val.val) % p + (s * a.val.val) % p) / p) * (a.val.val ^ (p - 1 - k) % p)) =
        ∑ a ∈ Finset.Ico 1 p, (((r * a) % p + (s * a) % p) / p) * (a ^ (p - 1 - k) % p) := by
      refine Finset.sum_bij (fun a _ => a.val.val) ?_ ?_ ?_ ?_
      · intro a _
        rw [Finset.mem_Ico]
        exact ⟨Nat.pos_of_ne_zero fun h0 => Units.ne_zero a ((ZMod.val_eq_zero _).mp h0), ZMod.val_lt _⟩
      · intro a₁ _ a₂ _ heq; ext; exact ZMod.val_injective p heq
      · intro n hn
        rw [Finset.mem_Ico] at hn
        have hne : (n : ZMod p) ≠ 0 := by
          rw [Ne, ZMod.natCast_eq_zero_iff]; exact Nat.not_dvd_of_pos_of_lt hn.1 hn.2
        refine ⟨Units.mk0 (n : ZMod p) hne, Finset.mem_univ _, ?_⟩
        change (n : ZMod p).val = n
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt hn.2]
      · intro _ _; rfl
    rw [hsum_eq] at hst
    have hcopS : Nat.Coprime (∑ a ∈ Finset.Ico 1 p, (((r * a) % p + (s * a) % p) / p) * (a ^ (p - 1 - k) % p)) p :=
      (hp.out.coprime_iff_not_dvd.mpr (mt Nat.mod_eq_zero_of_dvd hsum_ne0)).symm
    have hd1 : orderOf (e k) ∣ _ := orderOf_dvd_of_pow_eq_one hst
    have hd2 : orderOf (e k) ∣ p := orderOf_dvd_of_pow_eq_one (he_pow k)
    exact hek_ne1 (orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_one (hcopS.gcd_eq_one ▸ Nat.dvd_gcd hd1 hd2)))

end Stickelberger

end StickTest


namespace StickTest

def stickSumAux (p k r s : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | n + 2 =>
    let a := n + 1
    let c := ((r * a) % p + (s * a) % p) / p
    (stickSumAux p k r s a + if c == 0 then 0 else c * (a ^ (p - 1 - k) % p)) % p

lemma stickSumAux_eq (p k r s n : ℕ) :
    stickSumAux p k r s n =
      (∑ a ∈ Finset.Ico 1 n, (((r * a) % p + (s * a) % p) / p) * (a ^ (p - 1 - k) % p)) % p := by
  induction n with
  | zero => simp [stickSumAux]
  | succ n ih =>
    cases n with
    | zero => simp [stickSumAux]
    | succ m =>
      rw [show Finset.Ico 1 (m + 2) = insert (m + 1) (Finset.Ico 1 (m + 1)) by
        ext x; simp [Finset.mem_Ico]; omega]
      rw [Finset.sum_insert (by simp)]
      conv_rhs => rw [add_comm]
      set c := ((r * (m + 1)) % p + (s * (m + 1)) % p) / p
      change (stickSumAux p k r s (m + 1) + if c == 0 then 0 else c * ((m + 1) ^ (p - 1 - k) % p)) % p =
        ((∑ a ∈ Finset.Ico 1 (m + 1), (((r * a) % p + (s * a) % p) / p) * (a ^ (p - 1 - k) % p)) +
          c * ((m + 1) ^ (p - 1 - k) % p)) % p
      rw [ih]
      cases hc : (c == 0)
      · simp [Nat.add_mod]
      · simp [beq_iff_eq.mp hc, Nat.add_mod]

def stickS (p k : ℕ) : ℕ :=
  if (p == 17 && k == 9) || (p == 31 && (k == 11 || k == 21)) then 2 else 1

lemma stickS_bounds {p : ℕ} (hp : 3 < p) (k : ℕ) :
    0 < stickS p k ∧ stickS p k < p ∧ 1 + stickS p k ≠ p := by
  unfold stickS
  split_ifs <;> omega

def stickCheckAux (p : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 =>
    stickCheckAux p k &&
    (if k % 2 == 1 then stickSumAux p k 1 (stickS p k) p != 0 else true)

lemma stickCheckAux_spec {p n : ℕ} (h : stickCheckAux p n = true) :
    ∀ k < n, k % 2 = 1 → stickSumAux p k 1 (stickS p k) p ≠ 0 := by
  induction n with
  | zero => intro k hk; omega
  | succ n ih =>
    simp only [stickCheckAux, Bool.and_eq_true] at h
    intro k hk hodd
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
    · exact ih h.1 k hlt hodd
    · have h2 := h.2
      simp only [hodd, beq_self_eq_true, ↓reduceIte, bne_iff_ne, ne_eq] at h2
      exact h2

lemma hstick_of_stickCheck {p : ℕ} (hp : 3 < p) (h : stickCheckAux p (p - 1) = true) :
    ∀ k : ℕ, k < p - 1 → k % 2 = 1 →
      ∃ r s : ℕ, 0 < r ∧ r < p ∧ 0 < s ∧ s < p ∧ r + s ≠ p ∧
        (∑ a ∈ Finset.Ico 1 p, (((r * a) % p + (s * a) % p) / p) * (a ^ (p - 1 - k) % p)) % p ≠ 0 := by
  intro k hk hodd
  obtain ⟨hs0, hsp, h1s⟩ := stickS_bounds hp k
  refine ⟨1, stickS p k, by omega, by omega, hs0, hsp, h1s, ?_⟩
  rw [← stickSumAux_eq]
  exact stickCheckAux_spec h k hk hodd

end StickTest
end

section
namespace SReg.Cert
def mul (a: V) : V → V
| [] => []
| b::bs => add (scale b a) (0 :: mul a bs)
variable {R: Type*} [CommRing R] (x: R)
theorem ev_add (a b: V) : ev x (add a b) = ev x a + ev x b:= by
  induction a generalizing b with
  | nil => simp [add,ev]
  | cons c cs ih => cases b <;> simp [add,ev,ih] <;> ring
theorem ev_scale (n: ℤ) (a: V) : ev x (scale n a) = n * ev x a:= by
  induction a with
  | nil => simp [scale,ev]
  | cons c cs ih => simp [scale,ev] at ih ⊢; rw [ih]; ring
theorem ev_mul (a b: V) : ev x (mul a b) = ev x a * ev x b:= by
  induction b with
  | nil => simp [ev,mul]
  | cons c cs ih => simp [mul,ev_add,ev_scale,ev,ih]; ring
theorem step (a b r q phi: V) (h: mul a b = add (mul q phi) r) (hp: ev x phi = 0) : ev x a * ev x b = ev x r:= by
  rw [← ev_mul,h,ev_add,ev_mul,hp]; ring
end SReg.Cert
end

section
namespace SReg.Cert
variable {R: Type*} [CommRing R]
theorem rp377 (x: R) (a b: V) : ev x (a++b) = ev x a + x^a.length * ev x b:= by
  induction a with
  | nil => simp [ev]
  | cons c cs ih => simp [ev,ih,pow_succ]; ring
theorem ev_rot (x: R) (a: V) (h: x^a.length = 1) : ev x (rot a) = x * ev x a:= by
  induction a using List.reverseRecOn with
  | nil => simp [rot,ev]
  | append_singleton a b _ => simp [rot,rp377,ev,pow_succ] at h ⊢; linear_combination -(b: R)*h
theorem len_rot (a: V) (ha: a ≠ []) : (rot a).length = a.length:= by simp [rot]; have:=List.length_pos_iff.mpr ha; omega
theorem rotN_aux (x: R) (k: ℕ) (a: V) (ha: a ≠ []) (h: x^a.length = 1) : (rotN k a).length = a.length ∧ ev x (rotN k a) = x^k * ev x a:= by
  induction k with
  | zero => simp [rotN]
  | succ k ih =>
    change (rot (rotN k a)).length = _ ∧ ev x (rot (rotN k a)) = _
    have hn: rotN k a ≠ []:=fun hc => ha (List.length_eq_zero_iff.mp (by simpa [hc] using ih.1.symm))
    rw [len_rot _ hn,ev_rot _ _ (ih.1.symm ▸ h),ih.1,ih.2,pow_succ]; constructor <;> ring
end SReg.Cert
end

section
namespace SReg.Cert
variable {R: Type*} [CommRing R]
def act (k: ℕ) (a: V) : V → V
| [] => scale 0 a
| c::cs => add (scale c a) (rotN k (act k a cs))
theorem rp378 (a b: V) (h: a.length = b.length) : (add a b).length = a.length:= by
  induction a generalizing b with
  | nil => simpa [add] using h.symm
  | cons c cs ih => cases b <;> simp_all [add]
theorem act_aux (x: R) (k: ℕ) (a b: V) (ha: a ≠ []) (h: x^a.length = 1) : (act k a b).length = a.length ∧ ev x (act k a b) = ev x a * ev (x^k) b:= by
  induction b with
  | nil => simp [act,scale,ev]; simpa [scale] using ev_scale x 0 a
  | cons c cs ih =>
    have hn: act k a cs ≠ []:=fun hc => ha (List.length_eq_zero_iff.mp (by simpa [hc] using ih.1.symm))
    have he:=rotN_aux x k _ hn (ih.1.symm ▸ h)
    constructor
    · rw [act,rp378]; simp [scale]; simpa [scale,he.1] using ih.1.symm
    · rw [act,ev_add,ev_scale,he.2,ih.2,ev]; ring
def initV (p: ℕ) : V:=1 :: List.replicate (p-1) 0
def accum (p: ℕ) (b: V) : ℕ → V
| 0 => initV p
| k+1 => act (k+1) (accum p b k) b
theorem rp379 (x: R) (n: ℕ) : ev x (List.replicate n 0) = 0:= by induction n <;> simp_all [List.replicate_succ,ev]
theorem rp380 (x: R) (p: ℕ) (hp: 0 < p) (hx: x^p = 1) (b: V) (k: ℕ) : (accum p b k).length = p ∧ ev x (accum p b k) = ∏ i ∈ Finset.range k,ev (x^(i+1)) b:= by
  induction k with
  | zero => simp [accum,initV,ev,rp379]; omega
  | succ k ih =>
    have hn: accum p b k ≠ []:= by intro hh; simp [hh] at ih; omega
    obtain ⟨hl,he⟩:=act_aux x (k+1) (accum p b k) b hn (ih.1.symm ▸ hx)
    exact ⟨hl.trans ih.1,by rw [accum,he,Finset.prod_range_succ,ih.2]⟩
end SReg.Cert
end

section
namespace SReg.Cert
variable {R: Type*} [CommRing R] [IsDomain R]
theorem rep_ev (x: R) (c: ℤ) (n: ℕ) : ev x (List.replicate n c) = c * ∑ i ∈ Finset.range n,x^i:= by
  induction n with
  | zero => simp [ev]
  | succ n ih => rw [List.replicate_succ,ev,ih,Finset.sum_range_succ']; simp only [pow_zero,pow_succ,← Finset.sum_mul]; ring
theorem certify {p: ℕ} (hp: 1 < p) (n: ℕ) (b: V) (c: ℤ) (h: accum p b (p-1) = add [n] (List.replicate p c)) (x: R) (hx: IsPrimitiveRoot x p) : ∏ i ∈ Finset.range (p-1),ev (x^(i+1)) b = n:= by
  rw [← (rp380 x p (by omega) hx.pow_eq_one b (p-1)).2,h,ev_add,rep_ev,hx.geom_sum_eq_zero hp]; simp [ev]
end SReg.Cert
end

section
open NumberField IsCyclotomicExtension Polynomial Module Nat Ideal
open scoped NumberField
namespace SReg.Cert
lemma ev_map {R S: Type*} [CommRing R] [CommRing S] (e: R →+* S) (x: R) (b: V) : e (ev x b) = ev (e x) b:= by induction b with | nil => simp [ev] | cons a b ih => simp [ev,ih]
variable {p N: ℕ} [hp: Fact p.Prime] (K: Type*) [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]
lemma principalCert (b: V) (hpos: 0 < N)
    (hK: ∏ i ∈ Finset.range (p-1),ev ((zeta p ℚ K)^(i+1)) b = (N: K))
    (hO: ∏ i ∈ Finset.range (p-1),ev ((zeta_spec p ℚ K).toInteger^(i+1)) b = (N: 𝓞 K))
    (P: Ideal (𝓞 K)) [P.IsPrime] (hm: (N: 𝓞 K) ∈ P) (hN: absNorm P = N) : Submodule.IsPrincipal P:= by
  have hp':=hp.out
  have hc (i) (hi: i ∈ Finset.range (p-1)) : (i+1).Coprime p:= by
    rw [Nat.coprime_comm,Nat.Prime.coprime_iff_not_dvd hp']; exact Nat.not_dvd_of_pos_of_lt (by omega) (by have:=Finset.mem_range.mp hi; omega)
  have he (k) (hk: k.Coprime p) : Algebra.norm ℚ (ev ((zeta p ℚ K)^k) b) = Algebra.norm ℚ (ev (zeta p ℚ K) b):= by
    let h:=(zeta_spec p ℚ K).pow_of_coprime k hk
    let hir:=cyclotomic.irreducible_rat hp'.pos
    let e:=fromZetaAut h hir
    have hz: e (zeta p ℚ K) = (zeta p ℚ K)^k:=fromZetaAut_spec h hir
    have hg:=ev_map e.toRingEquiv.toRingHom (zeta p ℚ K) b
    change e (ev (zeta p ℚ K) b) = ev (e (zeta p ℚ K)) b at hg
    rw [← hz,← hg]; exact Algebra.norm_eq_of_algEquiv e _
  have h:=congrArg (Algebra.norm ℚ) hK
  rw [map_prod,Finset.prod_congr rfl (fun k hk => he _ (hc k hk)),Finset.prod_const,Finset.card_range] at h
  have hr: finrank ℚ K = p-1:= by rw [IsCyclotomicExtension.finrank (n:=p) K (cyclotomic.irreducible_rat hp'.pos),Nat.totient_prime hp']
  rw [Algebra.norm_natCast,hr] at h
  have hn: |Algebra.norm ℚ (ev (zeta p ℚ K) b)| = (N:ℚ):=(pow_left_inj₀ (abs_nonneg _) (by positivity) (by have:=hp'.two_le; omega: p-1 ≠ 0)).mp (by simpa [abs_pow] using congrArg abs h)
  rw [← hO] at hm
  obtain ⟨k,hk,hmem⟩:=IsPrime.prod_mem_iff.mp hm
  let a:=ev ((zeta_spec p ℚ K).toInteger^(k+1)) b
  rw [← he _ (hc k hk)] at hn
  have hn' : |Algebra.norm ℚ (algebraMap (𝓞 K) K a)| = N:= by rw [show a = _ from rfl,ev_map,map_pow]; exact hn
  rw [Algebra.norm_localization ℤ (nonZeroDivisors ℤ)] at hn'
  change |((Algebra.norm ℤ a: ℤ) : ℚ)| = N at hn'
  have ha: (Algebra.norm ℤ a).natAbs = N:= by
    have h: |(Algebra.norm ℤ a: ℤ)| = N:= by exact_mod_cast hn'
    exact_mod_cast (Int.natCast_natAbs _).trans h
  have hs: span {a} ≤ P:=(span_singleton_le_iff_mem _).mpr hmem
  obtain ⟨J,hJ⟩:=dvd_iff_le.mpr hs
  have ht:=congrArg absNorm hJ
  rw [absNorm_span_singleton,ha,map_mul,hN] at ht
  have htop: J = ⊤:=absNorm_eq_one_iff.mp (by nlinarith only [ht,hpos])
  exact ⟨a,by simpa [htop] using hJ.symm⟩
end SReg.Cert
end

section
open NumberField IsCyclotomicExtension Polynomial Module Nat Ideal
open scoped NumberField
namespace SReg.Cert
variable {p N: ℕ} [hp: Fact p.Prime] (K: Type*) [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]
lemma rp381 (b: V)
    (hK: ∏ i ∈ Finset.range (p-1),ev ((zeta p ℚ K)^(i+1)) b = (N: K))
    (k: ℕ) (hk: k.Coprime p) : |Algebra.norm ℚ (ev ((zeta p ℚ K)^k) b)| = (N: ℚ):= by
  have hp':=hp.out
  have hc (i) (hi: i ∈ Finset.range (p-1)) : (i+1).Coprime p:= by
    rw [Nat.coprime_comm,Nat.Prime.coprime_iff_not_dvd hp']; exact Nat.not_dvd_of_pos_of_lt (by omega) (by have:=Finset.mem_range.mp hi; omega)
  have he (k) (hk: k.Coprime p) : Algebra.norm ℚ (ev ((zeta p ℚ K)^k) b) = Algebra.norm ℚ (ev (zeta p ℚ K) b):= by
    let h:=(zeta_spec p ℚ K).pow_of_coprime k hk
    let hir:=cyclotomic.irreducible_rat hp'.pos
    let e:=fromZetaAut h hir
    have hz: e (zeta p ℚ K) = (zeta p ℚ K)^k:=fromZetaAut_spec h hir
    have hg:=ev_map e.toRingEquiv.toRingHom (zeta p ℚ K) b
    change e (ev (zeta p ℚ K) b) = ev (e (zeta p ℚ K)) b at hg
    rw [← hz,← hg]; exact Algebra.norm_eq_of_algEquiv e _
  have h:=congrArg (Algebra.norm ℚ) hK
  rw [map_prod,Finset.prod_congr rfl (fun k hk => he _ (hc k hk)),Finset.prod_const,Finset.card_range] at h
  have hr: finrank ℚ K = p-1:= by rw [IsCyclotomicExtension.finrank (n:=p) K (cyclotomic.irreducible_rat hp'.pos),Nat.totient_prime hp']
  rw [Algebra.norm_natCast,hr] at h
  have hn: |Algebra.norm ℚ (ev (zeta p ℚ K) b)| = (N:ℚ):=(pow_left_inj₀ (abs_nonneg _) (by positivity) (by have:=hp'.two_le; omega: p-1 ≠ 0)).mp (by simpa [abs_pow] using congrArg abs h)
  rwa [he _ hk]
end SReg.Cert
end

section
/-! Descend signed norm certificates to a quadratic subfield. -/
open NumberField IsCyclotomicExtension Polynomial Module Nat Ideal
open scoped NumberField
namespace SReg.Cert
variable {p N: ℕ} [hp: Fact p.Prime] (K: Type*) [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]
variable (F: Type*) [Field F] [NumberField F] [Algebra F K] [IsScalarTower ℚ F K] [FiniteDimensional F K]
theorem rp382 (b: V) (hpos: 0 < N) (d: finrank F K = 2)
    (hK: ∏ i ∈ Finset.range (p-1),ev ((zeta p ℚ K)^(i+1)) b = ((N^2: ℕ) : K))
    (a: ℕ → 𝓞 F) (ha: ∀ i ∈ Finset.range (p-1),algebraMap F K (a i: F) = ev ((zeta p ℚ K)^(i+1)) b)
    (P: Ideal (𝓞 F)) [P.IsPrime] (hm: (N: 𝓞 F) ∈ P) (hN: absNorm P = N) : Submodule.IsPrincipal P:= by
  have hO: ∏ i ∈ Finset.range (p-1),a i = ((N^2: ℕ) : 𝓞 F):= by
    apply RingOfIntegers.ext_iff.mpr
    apply (algebraMap F K).injective
    change algebraMap F K (algebraMap (𝓞 F) F _) = algebraMap F K (algebraMap (𝓞 F) F _)
    rw [map_prod,map_prod,map_natCast,map_natCast,← hK]; exact Finset.prod_congr rfl ha
  have hm2: ∏ i ∈ Finset.range (p-1),a i ∈ P:= by rw [hO,Nat.cast_pow]; rw [pow_two]; exact P.mul_mem_left _ hm
  obtain ⟨k,hk,hmem⟩:=IsPrime.prod_mem_iff.mp hm2
  have hc: (k+1).Coprime p:= by rw [Nat.coprime_comm,hp.out.coprime_iff_not_dvd]; exact Nat.not_dvd_of_pos_of_lt (by omega) (by have:=Finset.mem_range.mp hk; omega)
  have h:=rp381 K b hK (k+1) hc
  rw [← ha k hk,← Algebra.norm_norm (S:=F),Algebra.norm_algebraMap,d,map_pow,abs_pow,Nat.cast_pow] at h
  have hn:=(pow_left_inj₀ (abs_nonneg _) (Nat.cast_nonneg _) (by decide: (2:ℕ) ≠ 0)).mp h
  change |Algebra.norm ℚ (algebraMap (𝓞 F) F (a k))| = (N:ℚ) at hn
  rw [Algebra.norm_localization ℤ (nonZeroDivisors ℤ)] at hn
  change |((Algebra.norm ℤ (a k) : ℤ) : ℚ)| = N at hn
  have hZ: |(Algebra.norm ℤ (a k) : ℤ)| = N:= by exact_mod_cast hn
  have hA: (Algebra.norm ℤ (a k)).natAbs = N:= by exact_mod_cast (Int.natCast_natAbs _).trans hZ
  have hs: span {a k} ≤ P:=(span_singleton_le_iff_mem _).mpr hmem
  obtain ⟨J,hJ⟩:=dvd_iff_le.mpr hs
  have ht:=congrArg absNorm hJ
  rw [absNorm_span_singleton,hA,map_mul,hN] at ht
  have htop: J = ⊤:=absNorm_eq_one_iff.mp (by nlinarith only [ht,hpos])
  exact ⟨a k,by simpa [htop] using hJ.symm⟩
end SReg.Cert
end

section
namespace SReg.Cert
theorem rp383 {R: Type*} [CommRing R] (x: R) (k: ℕ) (a: V) (hk: k ≤ a.length) (h: x^a.length = 1) : (shift k a).length = a.length ∧ ev x (shift k a) = x^k * ev x a:= by
  let m:=a.length-k
  have ha:=rp377 x (a.take m) (a.drop m)
  rw [List.take_append_drop] at ha
  have hk' : (a.drop m).length = k:= by simp [m]; omega
  have hm: (a.take m).length = m:= by simp [m]
  have H: x^k * x^m = 1:= by rw [← pow_add,show k+m = a.length by dsimp [m];omega,h]
  constructor
  · simp [shift]
  · change ev x (a.drop m ++ a.take m) = _
    rw [rp377,hk',ha,hm,mul_add,← mul_assoc,H,one_mul,add_comm]
end SReg.Cert
end

section
namespace SReg.Cert.Speed
variable {R: Type*} [CommRing R]
theorem rp378 (a b: V) (h: a.length = b.length) : (add a b).length = a.length:= by
  induction a generalizing b with
  | nil => simpa [add] using h.symm
  | cons c cs ih => cases b <;> simp_all [add]
theorem act_aux (x: R) (k: ℕ) (a b: V) (ha: a ≠ []) (h: x^a.length = 1) : (act k a b).length = a.length ∧ ev x (act k a b) = ev x a * ev (x^k) b:= by
  induction b with
  | nil => simp [act,scale,ev]; simpa [scale] using ev_scale x 0 a
  | cons c cs ih =>
    have hn: act k a cs ≠ []:=fun hc => ha (List.length_eq_zero_iff.mp (by simpa [hc] using ih.1.symm))
    let u:=act k a cs
    have he: (if k ≤ u.length then shift k u else rotN k u).length = u.length ∧ ev x (if k ≤ u.length then shift k u else rotN k u) = x^k * ev x u:= by split <;> rename_i hk; exact rp383 x _ _ hk (ih.1.symm ▸ h); exact rotN_aux x k _ hn (ih.1.symm ▸ h)
    constructor
    · rw [act,rp378]; simp [scale]; exact (by simpa [scale,u] using (ih.1.symm.trans he.1.symm))
    · rw [act,ev_add,ev_scale,he.2,ih.2,ev]; ring
def accum (p: ℕ) (b: V) : ℕ → V
| 0 => initV p
| k+1 => act (k+1) (accum p b k) b
theorem rp379 (x: R) (n: ℕ) : ev x (List.replicate n 0) = 0:= by induction n <;> simp_all [List.replicate_succ,ev]
theorem rp380 (x: R) (p: ℕ) (hp: 0 < p) (hx: x^p = 1) (b: V) (k: ℕ) : (accum p b k).length = p ∧ ev x (accum p b k) = ∏ i ∈ Finset.range k,ev (x^(i+1)) b:= by
  induction k with
  | zero => simp [accum,initV,ev,rp379]; omega
  | succ k ih =>
    have hn: accum p b k ≠ []:= by intro hh; simp [hh] at ih; omega
    obtain ⟨hl,he⟩:=act_aux x (k+1) (accum p b k) b hn (ih.1.symm ▸ hx)
    exact ⟨hl.trans ih.1,by rw [accum,he,Finset.prod_range_succ,ih.2]⟩
end SReg.Cert.Speed
end

section
namespace SReg.Cert.Speed
variable {R: Type*} [CommRing R] [IsDomain R]
theorem rep_ev (x: R) (c: ℤ) (n: ℕ) : ev x (List.replicate n c) = c * ∑ i ∈ Finset.range n,x^i:= by
  induction n with
  | zero => simp [ev]
  | succ n ih => rw [List.replicate_succ,ev,ih,Finset.sum_range_succ']; simp only [pow_zero,pow_succ,← Finset.sum_mul]; ring
theorem certify {p: ℕ} (hp: 1 < p) (n: ℕ) (b: V) (c: ℤ) (h: accum p b (p-1) = add [n] (List.replicate p c)) (x: R) (hx: IsPrimitiveRoot x p) : ∏ i ∈ Finset.range (p-1),ev (x^(i+1)) b = n:= by
  rw [← (rp380 x p (by omega) hx.pow_eq_one b (p-1)).2,h,ev_add,rep_ev,hx.geom_sum_eq_zero hp]; simp [ev]
end SReg.Cert.Speed
end

section
open NumberField IsCyclotomicExtension Module Nat Ideal NumberField.IsCMField
open scoped NumberField
namespace SReg.Cert
variable {p: ℕ} [hp: Fact p.Prime]
lemma rp384 {R: Type*} [CommRing R] (x: R) (hx: x^p=1) (b: V)
    (h: Speed.act (p-1) (Speed.initV p) b = Speed.act 1 (Speed.initV p) b) : ev (x^(p-1)) b = ev x b:= by
  have hlen: (Speed.initV p).length = p:= by simp [Speed.initV]; have:=hp.out.pos; omega
  have hinit: ev x (Speed.initV p) = 1:= by simp [Speed.initV,ev,Speed.rp379]
  have hact k:=(Speed.act_aux x k (Speed.initV p) b (by simp [Speed.initV]) (hlen.symm ▸ hx)).2
  simpa [hinit] using (hact (p-1)).symm.trans ((congrArg (ev x) h).trans (hact 1))
variable (K: Type*) [Field K] [NumberField K] [IsCMField K] [IsCyclotomicExtension {p} ℚ K]
lemma conjZeta: complexConj K (zeta p ℚ K) = (zeta p ℚ K)^(p-1):= by
  have hz:=(zeta_spec p ℚ K).toInteger_isPrimitiveRoot
  let hu:=hz.isUnit_unit hp.out.ne_zero
  let u: Units.torsion K:=⟨(hz.isUnit hp.out.ne_zero).unit,(CommGroup.mem_torsion _).mpr ⟨p,hp.out.pos,by rw [isPeriodicPt_mul_iff_pow_eq_one]; exact hu.pow_eq_one⟩⟩
  have hc:=complexConj_torsion K u
  have hv: (u.val: K) = (zeta p ℚ K):= by simp [u]; rfl
  rw [hv] at hc; rw [hc]; apply inv_eq_of_mul_eq_one_right; rw [← _root_.pow_succ',Nat.sub_add_cancel hp.out.pos,(zeta_spec p ℚ K).pow_eq_one]
lemma realLift (b: V) (h: Speed.act (p-1) (Speed.initV p) b = Speed.act 1 (Speed.initV p) b) (k: ℕ) : ∃ y: 𝓞 (maximalRealSubfield K),algebraMap (maximalRealSubfield K) K (y: maximalRealSubfield K) = ev ((zeta p ℚ K)^k) b:= by
  let a:=ev ((zeta_spec p ℚ K).toInteger^k) b
  have ha: (a: K) = ev ((zeta p ℚ K)^k) b:= by change algebraMap (𝓞 K) K _ = _; rw [ev_map,map_pow]; rfl
  have hc: complexConj K (a: K) = (a: K):= by
    rw [ha]; change (complexConj K).toRingEquiv.toRingHom _ = _
    rw [ev_map,map_pow]; change ev ((complexConj K (zeta p ℚ K))^k) b = _
    rw [conjZeta,← pow_mul,Nat.mul_comm,pow_mul]; exact rp384 _ (by rw [← pow_mul,Nat.mul_comm,pow_mul,(zeta_spec p ℚ K).pow_eq_one,one_pow]) b h
  obtain ⟨y,hy⟩:=(IsCMField.RingOfIntegers.complexConj_eq_self_iff K a).mp hc
  exact ⟨y,hy.trans ha⟩
end SReg.Cert
end

section
/-! A real subfield discriminant bound via the relative different. -/
open NumberField IsCyclotomicExtension Module Nat
open scoped NumberField
namespace SReg
lemma rp385 {p: ℕ} [hp: Fact p.Prime] (K: Type*) [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K] (F: Type*) [Field F] [NumberField F] [Algebra F K] (h: finrank F K = 2) : (discr F).natAbs ≤ p ^ ((p-2)/2):= by
  have H:=natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow F (𝓞 F) K (𝓞 K)
  rw [h] at H
  have hK: (discr K).natAbs = p^(p-2):= by rw [IsCyclotomicExtension.Rat.discr_prime p K]; simp [Int.natAbs_mul,Int.natAbs_pow]
  have hd: (discr F).natAbs ^ 2 ∣ p^(p-2):=⟨_,by rw [← hK,H,mul_comm]⟩
  have hd' : (discr F).natAbs ∣ p^(p-2):=(dvd_pow_self _ (by decide: 2 ≠ 0)).trans hd
  obtain ⟨j,_,hj⟩:=(Nat.dvd_prime_pow hp.out).mp hd'
  rw [hj,← pow_mul,pow_dvd_pow_iff_le_right hp.out.one_lt] at hd
  rw [hj]; exact Nat.pow_le_pow_right hp.out.pos (by omega)
end SReg
end

section
open NumberField NumberField.InfinitePlace IsCyclotomicExtension Module Nat Real
open scoped NumberField
namespace SReg
local instance: Fact (Nat.Prime 23):=⟨by decide⟩
theorem rp386 (K: Type*) [Field K] [NumberField K] [IsCyclotomicExtension {23} ℚ K] (F: Type*) [Field F] [NumberField F] [IsTotallyReal F] [Algebra F K] [IsScalarTower ℚ F K] (h: finrank F K = 2) :
    ⌊(4 / π) ^ nrComplexPlaces F * ((finrank ℚ F)! / (finrank ℚ F) ^ (finrank ℚ F) * √|discr F|)⌋₊ < 901:= by
  have hK:=IsCyclotomicExtension.finrank (n:=23) K (Polynomial.cyclotomic.irreducible_rat (by decide))
  rw [← finrank_mul_finrank ℚ F K,h,Nat.totient_prime (by decide: Nat.Prime 23)] at hK
  have hD:=rp385 (p:=23) K F h
  change (discr F).natAbs ≤ 41426511213649 at hD
  have hR: |((discr F: ℤ) : ℝ)| ≤ 41426511213649:= by exact_mod_cast (Int.natCast_natAbs _).symm.le.trans (Int.ofNat_le.mpr hD)
  have hs: √|((discr F: ℤ) : ℝ)| ≤ 6436344:=(Real.sqrt_le_iff.mpr ⟨by positivity,hR.trans (by norm_num)⟩)
  apply (Nat.floor_lt (by positivity)).mpr
  rw [IsTotallyReal.nrComplexPlaces_eq_zero,pow_zero,one_mul,show finrank ℚ F = 11 by omega]
  norm_num [Nat.factorial] at * <;> linarith only [hs]
local instance: Fact (Nat.Prime 29):=⟨by decide⟩
theorem rp387 (K: Type*) [Field K] [NumberField K] [IsCyclotomicExtension {29} ℚ K] (F: Type*) [Field F] [NumberField F] [IsTotallyReal F] [Algebra F K] [IsScalarTower ℚ F K] (h: finrank F K = 2) :
    ⌊(4 / π) ^ nrComplexPlaces F * ((finrank ℚ F)! / (finrank ℚ F) ^ (finrank ℚ F) * √|discr F|)⌋₊ < 25131:= by
  have hK:=IsCyclotomicExtension.finrank (n:=29) K (Polynomial.cyclotomic.irreducible_rat (by decide))
  rw [← finrank_mul_finrank ℚ F K,h,Nat.totient_prime (by decide: Nat.Prime 29)] at hK
  have hD:=rp385 (p:=29) K F h
  change (discr F).natAbs ≤ 10260628712958602189 at hD
  have hR: |((discr F: ℤ) : ℝ)| ≤ 10260628712958602189:= by exact_mod_cast (Int.natCast_natAbs _).symm.le.trans (Int.ofNat_le.mpr hD)
  have hs: √|((discr F: ℤ) : ℝ)| ≤ 3203221615:=(Real.sqrt_le_iff.mpr ⟨by positivity,hR.trans (by norm_num)⟩)
  apply (Nat.floor_lt (by positivity)).mpr
  rw [IsTotallyReal.nrComplexPlaces_eq_zero,pow_zero,one_mul,show finrank ℚ F = 14 by omega]
  norm_num [Nat.factorial] at * <;> linarith only [hs]
end SReg
end

section
open NumberField IsCyclotomicExtension Ideal Module Nat
open scoped NumberField
namespace SReg
lemma rp388 {p q: ℕ} [hp: Fact p.Prime] [hq: Fact q.Prime] (K: Type*) [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K] (F: Type*) [Field F] [NumberField F] [Algebra F K] [IsScalarTower ℚ F K] (h: finrank F K = 2) (P: Ideal (𝓞 F)) [P.IsPrime] [P.LiesOver (span {(q:ℤ)})] :
    (q = p ∧ P.inertiaDeg ℤ = 1) ∨ (q ≠ p ∧ ∃ k,0 < k ∧ k ≤ 2 ∧ orderOf (q: ZMod p) = P.inertiaDeg ℤ * k):= by
  have hP: P ≠ ⊥:=Ideal.ne_bot_of_liesOver_of_ne_bot (p:=span {(q:ℤ)}) (by simp [hq.out.ne_zero]) P
  haveI:=(inferInstance: P.IsPrime).isMaximal hP
  obtain ⟨Q,hQ,hQP⟩:=Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S:=𝓞 K) P
  haveI:=LiesOver.trans Q P (span {(q:ℤ)})
  haveI: NoZeroSMulDivisors (𝓞 F) (𝓞 K):=⟨fun {a b} hab => by
    rw [Algebra.smul_def,_root_.mul_eq_zero] at hab
    exact hab.imp (fun ha => (FaithfulSMul.algebraMap_injective (𝓞 F) (𝓞 K)) (ha.trans (map_zero _).symm)) id⟩
  have ht:=Ideal.inertiaDeg_tower (R:=ℤ) P Q
  by_cases he: q = p
  · subst q; left; refine ⟨rfl,?_⟩
    rw [IsCyclotomicExtension.Rat.inertiaDeg_eq_of_prime p K Q] at ht
    exact Nat.eq_one_of_dvd_one ⟨_,ht⟩
  · right; refine ⟨he,Q.inertiaDeg (𝓞 F),Q.inertiaDeg_pos _,?_,?_⟩
    · rw [← h,← Ideal.inertiaDeg'_eq_inertiaDeg P Q]; exact Ideal.inertiaDeg_le_finrank _ F K Q hP
    · rw [← ht]; exact (IsCyclotomicExtension.Rat.inertiaDeg_eq_of_not_dvd (m:=p) q K Q (fun hd => ((Nat.dvd_prime hp.out).mp hd).elim hq.out.ne_one he)).symm
end SReg
end

section
open NumberField IsCyclotomicExtension Ideal Module Nat Algebra
open scoped NumberField
namespace SReg.Cert
variable {p N: ℕ} [hp: Fact p.Prime] (K: Type*) [Field K] [NumberField K] [IsCMField K] [IsCyclotomicExtension {p} ℚ K]
noncomputable def rp389 (b: V) (hN: 0 < N) (hs: Speed.act (p-1) (Speed.initV p) b = Speed.act 1 (Speed.initV p) b)
    (hn: ∏ i ∈ Finset.range (p-1),ev ((zeta p ℚ K)^(i+1)) b = ((N^2: ℕ) : K)) :=
  rp382 K (maximalRealSubfield K) b hN (IsQuadraticExtension.finrank_eq_two _ _) hn
    (fun i => (realLift K b hs (i+1)).choose) (fun i _ => (realLift K b hs (i+1)).choose_spec)
end SReg.Cert
end

section
namespace SReg.Cert.Pack
open SReg.Cert
def Pos (b: V):=∀ c ∈ b,0 ≤ c
lemma pos_cons {a: ℤ} {b: V} : Pos (a::b) ↔ 0 ≤ a ∧ Pos b:= by simp [Pos]
lemma pos_add {a b: V} (ha: Pos a) (hb: Pos b) : Pos (add a b):= by
  induction a generalizing b with
  | nil => exact hb
  | cons a as ih => cases b with
    | nil => exact ha
    | cons b bs => exact pos_cons.mpr ⟨add_nonneg (pos_cons.mp ha).1 (pos_cons.mp hb).1,ih (pos_cons.mp ha).2 (pos_cons.mp hb).2⟩
lemma rp390 {c: ℤ} {a: V} (hc: 0 ≤ c) (ha: Pos a) : Pos (scale c a):= by
  intro n hn; obtain ⟨t,ht,rfl⟩:=List.mem_map.mp hn; exact mul_nonneg hc (ha t ht)
lemma pos_rot {a: V} (h: Pos a) : Pos (rot a):= by
  induction a using List.reverseRecOn with
  | nil => simp [rot,Pos]
  | append_singleton a x _ => simpa [Pos,rot] using (show 0 ≤ x ∧ Pos a from ⟨h x (by simp),fun c hc => h c (by simp [hc])⟩)
lemma pos_rotN {a: V} (h: Pos a) (k) : Pos (rotN k a):= by induction k with | zero => exact h | succ k ih => exact pos_rot ih
lemma pos_act (k) {a b: V} (ha: Pos a) (hb: Pos b) : Pos (act k a b):= by
  induction b with
  | nil => exact rp390 le_rfl ha
  | cons c cs ih => exact pos_add (rp390 (pos_cons.mp hb).1 ha) (pos_rotN (ih (pos_cons.mp hb).2) _)
lemma rp391 (p k) {b: V} (hb: Pos b) : Pos (accum p b k):= by
  induction k with
  | zero => simp [accum,initV,Pos]
  | succ k ih => exact pos_act _ ih hb
lemma eval_one (a: V) : ev (1: ℤ) a = a.sum:= by induction a <;> simp_all [ev]
lemma rp392 {a: V} (ha: Pos a) {x: ℤ} (hx: x ∈ a) : x ≤ a.sum:= by
  induction a with
  | nil => simp at hx
  | cons c cs ih => rcases List.mem_cons.mp hx with rfl|hh
                    · simp only [List.sum_cons,le_add_iff_nonneg_right]; exact List.sum_nonneg (pos_cons.mp ha).2
                    · exact (ih (pos_cons.mp ha).2 hh).trans (by simp [(pos_cons.mp ha).1])
end SReg.Cert.Pack
end

section
namespace SReg.Cert.Pack
open SReg.Cert
lemma rp393 {B: ℤ} (hB: 1 < B) (a: V) (ha: ∀ x ∈ a,0 ≤ x ∧ x < B-1) : 0 ≤ ev B a ∧ ev B a ≤ B^a.length-1 ∧ (a ≠ [] → ev B a < B^a.length-1):= by
  induction a with
  | nil => simp [ev]
  | cons c cs ih =>
    have hc:=ha c (by simp)
    have ht:=ih (fun x hx => ha x (by simp [hx]))
    have hm:=mul_le_mul_of_nonneg_left ht.2.1 (show 0 ≤ B by omega)
    simp only [ev,Int.cast_id,List.length_cons,pow_succ]
    refine ⟨add_nonneg hc.1 (mul_nonneg (by omega) ht.1),?_,fun _ => ?_⟩ <;> nlinarith
lemma ev_inj {B: ℤ} (hB: 1 < B) {a b: V} (hl: a.length=b.length) (ha: ∀ x ∈ a,0 ≤ x ∧ x < B-1) (hb: ∀ x ∈ b,0 ≤ x ∧ x < B-1) (he: ev B a=ev B b) : a=b:= by
  induction a generalizing b with
  | nil => simpa using hl.symm
  | cons c cs ih =>
    cases b with
    | nil => simp at hl
    | cons d ds =>
      simp only [ev,Int.cast_id] at he
      have hc:=ha c (by simp); have hd:=hb d (by simp)
      have hh:=congrArg (· % B) he
      simp only [Int.add_mul_emod_self_left] at hh
      rw [Int.emod_eq_of_lt hc.1 (by omega),Int.emod_eq_of_lt hd.1 (by omega)] at hh
      subst d
      simp only [add_right_inj,mul_right_inj' (show B ≠ 0 by omega)] at he
      exact congrArg (c :: ·) (ih (by simpa using hl) (fun x hx => ha x (by simp [hx])) (fun x hx => hb x (by simp [hx])) he)
end SReg.Cert.Pack
end

section
namespace SReg.Cert.Pack
open SReg.Cert
lemma cast_ev (B: ℤ) (M: ℕ) (a: V) : ((ev B a: ℤ) : ZMod M) = ev (B: ZMod M) a:= by induction a <;> simp_all [ev]
lemma packed {p k: ℕ} (hp: 0 < p) (b a: V) (B: ℤ) (M: ℕ) (hB: 1 < B) (hM: (M:ℤ)=B^p-1) (hroot: (B: ZMod M)^p=1) (hb: Pos b) (hl: a.length=p) (ha: ∀ x ∈ a,0 ≤ x ∧ x < B-1) (hs: b.sum^k < B-1) (he: ∏ i ∈ Finset.range k,ev ((B: ZMod M)^(i+1)) b = ev (B: ZMod M) a) : accum p b k = a:= by
  obtain ⟨hlen,hv⟩:=rp380 (B: ZMod M) p hp hroot b k
  have ho:=(rp380 (1:ℤ) p hp (one_pow _) b k).2
  simp only [one_pow,eval_one,Finset.prod_const,Finset.card_range] at ho
  have hpos:=rp391 p k hb
  have hds: ∀ x ∈ accum p b k,0 ≤ x ∧ x < B-1:=fun x hx => ⟨hpos x hx,(rp392 hpos hx).trans_lt (ho.symm ▸ hs)⟩
  apply ev_inj hB (hlen.trans hl.symm) hds ha
  have he' : ((ev B (accum p b k) : ℤ) : ZMod M) = ((ev B a: ℤ) : ZMod M):= by rw [cast_ev,cast_ev,hv,he]
  rw [ZMod.intCast_eq_intCast_iff'] at he'
  obtain ⟨h1,_,h2⟩:=rp393 hB _ hds
  obtain ⟨h3,_,h4⟩:=rp393 hB _ ha
  rw [hlen] at h2
  rw [hl] at h4
  rw [Int.emod_eq_of_lt h1 (by rw [hM]; apply h2; intro hh; simp [hh] at hlen; omega),Int.emod_eq_of_lt h3 (by rw [hM]; apply h4; intro hh; simp [hh] at hl; omega)] at he'
  exact he'
end SReg.Cert.Pack
end

section
namespace SReg.Cert.Pack
lemma run {p: ℕ} (hp: 1 < p) (n: ℕ) (b: V) (c B: ℤ) (M: ℕ) (hB: 1 < B) (hM: (M:ℤ)=B^p-1) (hroot: (B: ZMod M)^p=1) (hb: b.all (fun x => decide (0 ≤ x)) = true) (hl: (target p n c).length=p) (ha: (target p n c).all (fun x => decide (0 ≤ x ∧ x < B-1)) = true) (hs: b.sum^(p-1) < B-1) (he: ∏ i ∈ Finset.range (p-1),ev ((B: ZMod M)^(i+1)) b = ev (B: ZMod M) (target p n c)) {R: Type*} [CommRing R] [IsDomain R] (x: R) (hx: IsPrimitiveRoot x p) : ∏ i ∈ Finset.range (p-1),ev (x^(i+1)) b = (n:R):= by
  apply certify hp n b c _ x hx
  exact packed (by omega) b _ B M hB hM hroot (by simpa [Pos] using hb) hl (by simpa [target] using ha) hs he
end SReg.Cert.Pack
end

section
open NumberField IsCyclotomicExtension Ideal
open scoped NumberField
namespace SReg.Cert.OneTable
/-- A single check for a symmetric element of full-field norm N². -/
theorem sound {p N: ℕ} [hp: Fact p.Prime] (K: Type*) [Field K] [NumberField K] [IsCMField K] [IsCyclotomicExtension {p} ℚ K] (b: V) (hg: good p N b) (P: Ideal (𝓞 (maximalRealSubfield K))) [P.IsPrime] (hm: (N: 𝓞 (maximalRealSubfield K)) ∈ P) (he: absNorm P = N) : Submodule.IsPrincipal P:= by
  simp only [good,decide_eq_true_eq] at hg
  obtain ⟨hn,hs,hB,hM,hr,hb,hl,ha,hsum,hprod⟩:=hg
  exact rp389 K b hn hs (Pack.run hp.out.one_lt _ _ _ _ _ hB hM (rootM_sound _ _ _ hr) hb hl ha hsum (prodM_sound _ _ _ _ _ hprod) _ (zeta_spec p ℚ K)) P hm he
end SReg.Cert.OneTable
end


section
/-! Descend signed norm certificates to a quadratic subfield. -/
open NumberField IsCyclotomicExtension Polynomial Module Nat Ideal
open scoped NumberField
namespace SReg.Cert
variable {p N: ℕ} [hp: Fact p.Prime] (K: Type*) [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]
variable (F: Type*) [Field F] [NumberField F] [Algebra F K] [IsScalarTower ℚ F K] [FiniteDimensional F K]
theorem rp394 (b: V) (hpos: 0 < N) (d: finrank F K = 2)
    (hK: ∏ i ∈ Finset.range (p-1),ev ((zeta p ℚ K)^(i+1)) b = ((N^2: ℕ) : K))
    (a: ℕ → 𝓞 F) (ha: ∀ i ∈ Finset.range (p-1),algebraMap F K (a i: F) = ev ((zeta p ℚ K)^(i+1)) b)
    (P: Ideal (𝓞 F)) [P.IsPrime] (hm: (N: 𝓞 F) ∈ P) (hN: N ≤ absNorm P) : Submodule.IsPrincipal P:= by
  have hO: ∏ i ∈ Finset.range (p-1),a i = ((N^2: ℕ) : 𝓞 F):= by
    apply RingOfIntegers.ext_iff.mpr
    apply (algebraMap F K).injective
    change algebraMap F K (algebraMap (𝓞 F) F _) = algebraMap F K (algebraMap (𝓞 F) F _)
    rw [map_prod,map_prod,map_natCast,map_natCast,← hK]; exact Finset.prod_congr rfl ha
  have hm2: ∏ i ∈ Finset.range (p-1),a i ∈ P:= by rw [hO,Nat.cast_pow]; rw [pow_two]; exact P.mul_mem_left _ hm
  obtain ⟨k,hk,hmem⟩:=IsPrime.prod_mem_iff.mp hm2
  have hc: (k+1).Coprime p:= by rw [Nat.coprime_comm,hp.out.coprime_iff_not_dvd]; exact Nat.not_dvd_of_pos_of_lt (by omega) (by have:=Finset.mem_range.mp hk; omega)
  have h:=rp381 K b hK (k+1) hc
  rw [← ha k hk,← Algebra.norm_norm (S:=F),Algebra.norm_algebraMap,d,map_pow,abs_pow,Nat.cast_pow] at h
  have hn:=(pow_left_inj₀ (abs_nonneg _) (Nat.cast_nonneg _) (by decide: (2:ℕ) ≠ 0)).mp h
  change |Algebra.norm ℚ (algebraMap (𝓞 F) F (a k))| = (N:ℚ) at hn
  rw [Algebra.norm_localization ℤ (nonZeroDivisors ℤ)] at hn
  change |((Algebra.norm ℤ (a k) : ℤ) : ℚ)| = N at hn
  have hZ: |(Algebra.norm ℤ (a k) : ℤ)| = N:= by exact_mod_cast hn
  have hA: (Algebra.norm ℤ (a k)).natAbs = N:= by exact_mod_cast (Int.natCast_natAbs _).trans hZ
  have hs: span {a k} ≤ P:=(span_singleton_le_iff_mem _).mpr hmem
  obtain ⟨J,hJ⟩:=dvd_iff_le.mpr hs
  have ht:=congrArg absNorm hJ
  rw [absNorm_span_singleton,hA,map_mul] at ht
  have hj: absNorm J ≠ 0:= by intro hz; rw [hz,mul_zero] at ht; omega
  have htop: J = ⊤:=absNorm_eq_one_iff.mp (by nlinarith only [ht,hpos,hN,Nat.one_le_iff_ne_zero.mpr hj])
  exact ⟨a k,by simpa [htop] using hJ.symm⟩
end SReg.Cert
end

section
open NumberField IsCyclotomicExtension Ideal Module Nat Algebra
open scoped NumberField
namespace SReg.Cert
variable {p N: ℕ} [hp: Fact p.Prime] (K: Type*) [Field K] [NumberField K] [IsCMField K] [IsCyclotomicExtension {p} ℚ K]
noncomputable def rp395 (b: V) (hN: 0 < N) (hs: Speed.act (p-1) (Speed.initV p) b = Speed.act 1 (Speed.initV p) b)
    (hn: ∏ i ∈ Finset.range (p-1),ev ((zeta p ℚ K)^(i+1)) b = ((N^2: ℕ) : K)) :=
  rp394 K (maximalRealSubfield K) b hN (IsQuadraticExtension.finrank_eq_two _ _) hn
    (fun i => (realLift K b hs (i+1)).choose) (fun i _ => (realLift K b hs (i+1)).choose_spec)
end SReg.Cert
end

section
open NumberField IsCyclotomicExtension Ideal
open scoped NumberField
namespace SReg.Cert.OneTableLE
/-- A single check for a symmetric element of full-field norm N². -/
def good (p N: ℕ) (b: V) : Bool :=
  let n:=N^2
  let c: ℤ:=(b.sum^(p-1)-n)/p
  let B: ℤ:=b.sum^(p-1)+2
  let M: ℕ:=(b.sum.toNat^(p-1)+2)^p-1
  decide (0 < N ∧ Speed.act (p-1) (Speed.initV p) b = Speed.act 1 (Speed.initV p) b ∧
    1 < B ∧ (M: ℤ) = B^p-1 ∧ B^p%(M:ℤ)=1 ∧ b.all (fun x => decide (0 ≤ x)) = true ∧
    (Pack.target p n c).length=p ∧ (Pack.target p n c).all (fun x => decide (0 ≤ x ∧ x < B-1)) = true ∧
    b.sum^(p-1) < B-1 ∧ prodM M B b (p-1) = valM M B (Pack.target p n c))
theorem sound {p N: ℕ} [hp: Fact p.Prime] (K: Type*) [Field K] [NumberField K] [IsCMField K] [IsCyclotomicExtension {p} ℚ K] (b: V) (hg: good p N b) (P: Ideal (𝓞 (maximalRealSubfield K))) [P.IsPrime] (hm: (N: 𝓞 (maximalRealSubfield K)) ∈ P) (he: N ≤ absNorm P) : Submodule.IsPrincipal P:= by
  simp only [good,decide_eq_true_eq] at hg
  obtain ⟨hn,hs,hB,hM,hr,hb,hl,ha,hsum,hprod⟩:=hg
  exact rp395 K b hn hs (Pack.run hp.out.one_lt _ _ _ _ _ hB hM (rootM_sound _ _ _ hr) hb hl ha hsum (prodM_sound _ _ _ _ _ hprod) _ (zeta_spec p ℚ K)) P hm he
end SReg.Cert.OneTableLE
end

section
open NumberField IsCyclotomicExtension Ideal Module Nat Algebra
open scoped NumberField
namespace SReg.Cert.OneTable
theorem pid {p B: ℕ} [hp: Fact p.Prime] (K: Type*) [Field K] [NumberField K] [IsCMField K] [IsCyclotomicExtension {p} ℚ K] (rs: List Row)
    (hg: rs.all (fun r => good p r.1 (unpack p r)))
    (hb: ⌊(4 / Real.pi) ^ InfinitePlace.nrComplexPlaces (maximalRealSubfield K) * ((finrank ℚ (maximalRealSubfield K))! / (finrank ℚ (maximalRealSubfield K)) ^ (finrank ℚ (maximalRealSubfield K)) * Real.sqrt |discr (maximalRealSubfield K)|)⌋₊ < B)
    (hc: ∀ q f: ℕ,q.Prime → 0 < f → q^f < B → (q = p ∨ (q: ZMod p)^(f*2)=1) → covers rs q (q^f)) : IsPrincipalIdealRing (𝓞 (maximalRealSubfield K)):= by
  let F:=maximalRealSubfield K
  apply RingOfIntegers.isPrincipalIdealRing_of_isPrincipal_of_pow_le_of_mem_primesOver_of_mem_Icc
  intro q _ hq P hP hle
  haveI: Fact q.Prime:=⟨hq⟩
  haveI: P.IsPrime:=hP.1
  haveI: P.LiesOver (span {(q: ℤ)}):=hP.2
  let f:=P.inertiaDeg ℤ
  have hdeg: q^f = absNorm P:=pow_inertiaDeg q P
  have h:=hc q f hq (P.inertiaDeg_pos _) (hle.trans_lt hb) (by
    rcases rp388 (p:=p) (q:=q) K F (IsQuadraticExtension.finrank_eq_two _ _) P with ⟨he,_⟩|⟨_,k,hk,hk',ho⟩
    · exact Or.inl he
    right
    have hpow:=pow_orderOf_eq_one (q: ZMod p)
    change orderOf (q: ZMod p) = f*k at ho
    rw [ho] at hpow
    rcases (show k = 1 ∨ k = 2 by omega) with h|h
    · rw [h,mul_one] at hpow; simp [pow_mul,hpow]
    · simpa [h] using hpow)
  obtain ⟨r,hr,hv⟩:=List.any_eq_true.mp h
  obtain ⟨hd,hN⟩:=of_decide_eq_true hv
  have hgood:=List.all_eq_true.mp hg r hr
  apply OneTableLE.sound K (unpack p r) hgood P _ (hN.trans_eq hdeg)
  obtain ⟨k,hk⟩:=hd
  rw [hk,Nat.cast_mul]
  apply Ideal.mul_mem_right
  have: (q: ℤ) ∈ P.under ℤ:=(P.over_def (span {(q: ℤ)})) ▸ subset_span (Set.mem_singleton _)
  change algebraMap ℤ (𝓞 F) (q: ℤ) ∈ P at this
  simpa using this
end SReg.Cert.OneTable
end


section
open NumberField NumberField.InfinitePlace IsCyclotomicExtension Module Nat Real
open scoped NumberField
namespace SReg
local instance: Fact (Nat.Prime 31):=⟨by decide⟩
theorem rp476 (K: Type*) [Field K] [NumberField K] [IsCyclotomicExtension {31} ℚ K] (F: Type*) [Field F] [NumberField F] [IsTotallyReal F] [Algebra F K] [IsScalarTower ℚ F K] (h: finrank F K = 2) :
    ⌊(4 / π) ^ nrComplexPlaces F * ((finrank ℚ F)! / (finrank ℚ F) ^ (finrank ℚ F) * √|discr F|)⌋₊ < 82161:= by
  have hK:=IsCyclotomicExtension.finrank (n:=31) K (Polynomial.cyclotomic.irreducible_rat (by decide))
  rw [← finrank_mul_finrank ℚ F K,h,Nat.totient_prime (by decide: Nat.Prime 31)] at hK
  have hD:=rp385 (p:=31) K F h
  change (discr F).natAbs ≤ 756943935220796320321 at hD
  have hR: |((discr F: ℤ) : ℝ)| ≤ 756943935220796320321:= by exact_mod_cast (Int.natCast_natAbs _).symm.le.trans (Int.ofNat_le.mpr hD)
  have hs: √|((discr F: ℤ) : ℝ)| ≤ 27512614112:=(Real.sqrt_le_iff.mpr ⟨by positivity,hR.trans (by norm_num)⟩)
  apply (Nat.floor_lt (by positivity)).mpr
  rw [IsTotallyReal.nrComplexPlaces_eq_zero,pow_zero,one_mul,show finrank ℚ F = 15 by omega]
  norm_num [Nat.factorial] at * <;> linarith only [hs]
end SReg
end

section
open NumberField NumberField.InfinitePlace IsCyclotomicExtension Module Nat Real
open scoped NumberField
namespace SReg
local instance: Fact (Nat.Prime 17):=⟨by decide⟩
theorem rp477 (K: Type*) [Field K] [NumberField K] [IsCyclotomicExtension {17} ℚ K] (F: Type*) [Field F] [NumberField F] [IsTotallyReal F] [Algebra F K] [IsScalarTower ℚ F K] (h: finrank F K = 2) :
    ⌊(4 / π) ^ nrComplexPlaces F * ((finrank ℚ F)! / (finrank ℚ F) ^ (finrank ℚ F) * √|discr F|)⌋₊ < 49:= by
  have hK:=IsCyclotomicExtension.finrank (n:=17) K (Polynomial.cyclotomic.irreducible_rat (by decide))
  rw [← finrank_mul_finrank ℚ F K,h,Nat.totient_prime (by decide: Nat.Prime 17)] at hK
  have hD:=rp385 (p:=17) K F h
  change (discr F).natAbs ≤ 410338673 at hD
  have hR: |((discr F: ℤ) : ℝ)| ≤ 410338673:= by exact_mod_cast (Int.natCast_natAbs _).symm.le.trans (Int.ofNat_le.mpr hD)
  have hs: √|((discr F: ℤ) : ℝ)| ≤ 20257:=(Real.sqrt_le_iff.mpr ⟨by positivity,hR.trans (by norm_num)⟩)
  apply (Nat.floor_lt (by positivity)).mpr
  rw [IsTotallyReal.nrComplexPlaces_eq_zero,pow_zero,one_mul,show finrank ℚ F = 8 by omega]
  norm_num [Nat.factorial] at * <;> linarith only [hs]
local instance: Fact (Nat.Prime 19):=⟨by decide⟩
theorem rp478 (K: Type*) [Field K] [NumberField K] [IsCyclotomicExtension {19} ℚ K] (F: Type*) [Field F] [NumberField F] [IsTotallyReal F] [Algebra F K] [IsScalarTower ℚ F K] (h: finrank F K = 2) :
    ⌊(4 / π) ^ nrComplexPlaces F * ((finrank ℚ F)! / (finrank ℚ F) ^ (finrank ℚ F) * √|discr F|)⌋₊ < 123:= by
  have hK:=IsCyclotomicExtension.finrank (n:=19) K (Polynomial.cyclotomic.irreducible_rat (by decide))
  rw [← finrank_mul_finrank ℚ F K,h,Nat.totient_prime (by decide: Nat.Prime 19)] at hK
  have hD:=rp385 (p:=19) K F h
  change (discr F).natAbs ≤ 16983563041 at hD
  have hR: |((discr F: ℤ) : ℝ)| ≤ 16983563041:= by exact_mod_cast (Int.natCast_natAbs _).symm.le.trans (Int.ofNat_le.mpr hD)
  have hs: √|((discr F: ℤ) : ℝ)| ≤ 130322:=(Real.sqrt_le_iff.mpr ⟨by positivity,hR.trans (by norm_num)⟩)
  apply (Nat.floor_lt (by positivity)).mpr
  rw [IsTotallyReal.nrComplexPlaces_eq_zero,pow_zero,one_mul,show finrank ℚ F = 9 by omega]
  norm_num [Nat.factorial] at * <;> linarith only [hs]
end SReg
end

section
open NumberField NumberField.InfinitePlace IsCyclotomicExtension Module Nat Real Ideal Algebra
open scoped NumberField
namespace SReg
local instance: Fact (Nat.Prime 11):=⟨by decide⟩
theorem rp479 (K: Type*) [Field K] [NumberField K] [IsCyclotomicExtension {11} ℚ K] (F: Type*) [Field F] [NumberField F] [IsTotallyReal F] [Algebra F K] [IsScalarTower ℚ F K] (h: finrank F K = 2) :
    ⌊(4 / π) ^ nrComplexPlaces F * ((finrank ℚ F)! / (finrank ℚ F) ^ (finrank ℚ F) * √|discr F|)⌋₊ < 5:= by
  have hK:=IsCyclotomicExtension.finrank (n:=11) K (Polynomial.cyclotomic.irreducible_rat (by decide))
  rw [← finrank_mul_finrank ℚ F K,h,Nat.totient_prime (by decide: Nat.Prime 11)] at hK
  have hD:=rp385 (p:=11) K F h
  change (discr F).natAbs ≤ 14641 at hD
  have hR: |((discr F: ℤ) : ℝ)| ≤ 14641:= by exact_mod_cast (Int.natCast_natAbs _).symm.le.trans (Int.ofNat_le.mpr hD)
  have hs: √|((discr F: ℤ) : ℝ)| ≤ 122:=(Real.sqrt_le_iff.mpr ⟨by positivity,hR.trans (by norm_num)⟩)
  apply (Nat.floor_lt (by positivity)).mpr
  rw [IsTotallyReal.nrComplexPlaces_eq_zero,pow_zero,one_mul,show finrank ℚ F = 5 by omega]
  norm_num [Nat.factorial] at * <;> linarith only [hs]
theorem rp480 (K: Type*) [Field K] [NumberField K] [IsCyclotomicExtension {11} ℚ K] : IsPrincipalIdealRing (𝓞 (maximalRealSubfield K)):= by
  haveI:=IsCyclotomicExtension.Rat.isCMField K (S:={11}) ⟨11,rfl,by decide⟩
  let F:=maximalRealSubfield K
  have hd:=IsQuadraticExtension.finrank_eq_two F K
  apply RingOfIntegers.isPrincipalIdealRing_of_isPrincipal_of_pow_le_of_mem_primesOver_of_mem_Icc
  intro q _ hq P hP hle
  haveI: Fact q.Prime:=⟨hq⟩
  haveI: P.IsPrime:=hP.1
  haveI: P.LiesOver (span {(q: ℤ)}):=hP.2
  have hlt:=lt_of_le_of_lt hle (rp479 K F hd)
  set f:=P.inertiaDeg ℤ with hf
  have hfpos: 0 < f:=P.inertiaDeg_pos ℤ
  exfalso
  exact show False from by
    rcases rp388 (p:=11) (q:=q) K F hd P with ⟨he,hd⟩|⟨_,k,hk,hk',ho⟩
    · rw [he,hf,hd] at hlt; norm_num at hlt
    · have hpow:=pow_orderOf_eq_one (q: ZMod 11)
      change orderOf (q: ZMod 11) = f*k at ho
      have hsq: (q: ZMod 11)^(f*2) = 1:= by
        rw [ho] at hpow
        rcases (show k = 1 ∨ k = 2 by omega) with h|h
        · rw [h,mul_one] at hpow; simp [pow_mul,hpow]
        · simpa [h] using hpow
      have hq' : q < 5:=lt_of_le_of_lt (Nat.le_self_pow hfpos.ne' _) hlt
      have hf' : f < 6:= by by_contra! hh; have:=(Nat.pow_le_pow_left hq.two_le 6).trans (Nat.pow_le_pow_right hq.pos hh); omega
      have C: ∀ a: Fin 5,a.val.Prime → ∀ b: Fin 6,0 < b.val → a.val^b.val < 5 → (a.val: ZMod 11)^(b.val*2)=1 → False:= by decide
      exact C ⟨q,hq'⟩ hq ⟨f,hf'⟩ hfpos hlt hsq

local instance: Fact (Nat.Prime 13):=⟨by decide⟩
theorem rp481 (K: Type*) [Field K] [NumberField K] [IsCyclotomicExtension {13} ℚ K] (F: Type*) [Field F] [NumberField F] [IsTotallyReal F] [Algebra F K] [IsScalarTower ℚ F K] (h: finrank F K = 2) :
    ⌊(4 / π) ^ nrComplexPlaces F * ((finrank ℚ F)! / (finrank ℚ F) ^ (finrank ℚ F) * √|discr F|)⌋₊ < 10:= by
  have hK:=IsCyclotomicExtension.finrank (n:=13) K (Polynomial.cyclotomic.irreducible_rat (by decide))
  rw [← finrank_mul_finrank ℚ F K,h,Nat.totient_prime (by decide: Nat.Prime 13)] at hK
  have hD:=rp385 (p:=13) K F h
  change (discr F).natAbs ≤ 371293 at hD
  have hR: |((discr F: ℤ) : ℝ)| ≤ 371293:= by exact_mod_cast (Int.natCast_natAbs _).symm.le.trans (Int.ofNat_le.mpr hD)
  have hs: √|((discr F: ℤ) : ℝ)| ≤ 610:=(Real.sqrt_le_iff.mpr ⟨by positivity,hR.trans (by norm_num)⟩)
  apply (Nat.floor_lt (by positivity)).mpr
  rw [IsTotallyReal.nrComplexPlaces_eq_zero,pow_zero,one_mul,show finrank ℚ F = 6 by omega]
  norm_num [Nat.factorial] at * <;> linarith only [hs]
theorem rp482 (K: Type*) [Field K] [NumberField K] [IsCyclotomicExtension {13} ℚ K] : IsPrincipalIdealRing (𝓞 (maximalRealSubfield K)):= by
  haveI:=IsCyclotomicExtension.Rat.isCMField K (S:={13}) ⟨13,rfl,by decide⟩
  let F:=maximalRealSubfield K
  have hd:=IsQuadraticExtension.finrank_eq_two F K
  apply RingOfIntegers.isPrincipalIdealRing_of_isPrincipal_of_pow_le_of_mem_primesOver_of_mem_Icc
  intro q _ hq P hP hle
  haveI: Fact q.Prime:=⟨hq⟩
  haveI: P.IsPrime:=hP.1
  haveI: P.LiesOver (span {(q: ℤ)}):=hP.2
  have hlt:=lt_of_le_of_lt hle (rp481 K F hd)
  set f:=P.inertiaDeg ℤ with hf
  have hfpos: 0 < f:=P.inertiaDeg_pos ℤ
  exfalso
  exact show False from by
    rcases rp388 (p:=13) (q:=q) K F hd P with ⟨he,hd⟩|⟨_,k,hk,hk',ho⟩
    · rw [he,hf,hd] at hlt; norm_num at hlt
    · have hpow:=pow_orderOf_eq_one (q: ZMod 13)
      change orderOf (q: ZMod 13) = f*k at ho
      have hsq: (q: ZMod 13)^(f*2) = 1:= by
        rw [ho] at hpow
        rcases (show k = 1 ∨ k = 2 by omega) with h|h
        · rw [h,mul_one] at hpow; simp [pow_mul,hpow]
        · simpa [h] using hpow
      have hq' : q < 10:=lt_of_le_of_lt (Nat.le_self_pow hfpos.ne' _) hlt
      have hf' : f < 6:= by by_contra! hh; have:=(Nat.pow_le_pow_left hq.two_le 6).trans (Nat.pow_le_pow_right hq.pos hh); omega
      have C: ∀ a: Fin 10,a.val.Prime → ∀ b: Fin 6,0 < b.val → a.val^b.val < 10 → (a.val: ZMod 13)^(b.val*2)=1 → False:= by decide
      exact C ⟨q,hq'⟩ hq ⟨f,hf'⟩ hfpos hlt hsq

end SReg
end

open NumberField IsCyclotomicExtension Polynomial Nat
open scoped NumberField
namespace SReg
lemma of_pid (p: ℕ) [hp: Fact p.Prime] (h: IsPrincipalIdealRing (𝓞 (CyclotomicField p ℚ))) : p ∈ RegularPrimes.regularPrimes:= by
  refine ⟨hp.out,?_⟩
  change p.Coprime (classNumber (CyclotomicField p ℚ))
  rw [classNumber_eq_one_iff.mpr h]
  simp
local instance (p: ℕ) [NeZero p] : IsCyclotomicExtension {p} ℚ (CyclotomicField p ℚ):=CyclotomicField.instIsCyclotomicExtensionSingletonNatSetOfCharZero p ℚ
local instance: Fact (Nat.Prime 5):=⟨by decide⟩
lemma three: 3 ∈ RegularPrimes.regularPrimes:=of_pid 3 (IsCyclotomicExtension.Rat.three_pid _)
lemma five: 5 ∈ RegularPrimes.regularPrimes:=of_pid 5 (IsCyclotomicExtension.Rat.five_pid _)
lemma two: 2 ∈ RegularPrimes.regularPrimes:= by
  let K:=CyclotomicField 2 ℚ
  apply of_pid
  apply RingOfIntegers.isPrincipalIdealRing_of_abs_discr_lt
  rw [IsCyclotomicExtension.Rat.discr_prime 2 K,IsCyclotomicExtension.finrank (n:=2) K (cyclotomic.irreducible_rat (by decide)),IsCyclotomicExtension.Rat.nrComplexPlaces_eq_totient_div_two 2,Nat.totient_prime Nat.prime_two]
  norm_num
open Module NumberField.InfinitePlace Real Ideal
local instance: Fact (Nat.Prime 7):=⟨by decide⟩
lemma seven: 7 ∈ RegularPrimes.regularPrimes:= by
  let K:=CyclotomicField 7 ℚ
  apply of_pid
  apply RingOfIntegers.isPrincipalIdealRing_of_isPrincipal_of_pow_le_of_mem_primesOver_of_mem_Icc
  intro p hm hp P hP hle
  have hb: ⌊(4 / π) ^ nrComplexPlaces K * ((finrank ℚ K)! / (finrank ℚ K) ^ (finrank ℚ K) * √|discr K|)⌋₊ < 5:= by
    apply (Nat.floor_lt (by positivity)).mpr
    rw [IsCyclotomicExtension.Rat.discr_prime 7 K,IsCyclotomicExtension.finrank (n:=7) K (cyclotomic.irreducible_rat (by decide)),IsCyclotomicExtension.Rat.nrComplexPlaces_eq_totient_div_two 7,Nat.totient_prime (by decide: Nat.Prime 7)]
    norm_num [Nat.factorial]
    have hπ: 4 / π ≤ (4 / 3: ℝ):= by gcongr; exact pi_gt_three.le
    have hs: √(16807: ℝ) ≤ 130:= by rw [Real.sqrt_le_iff]; norm_num
    nlinarith only [mul_le_mul (pow_le_pow_left₀ (by positivity) hπ 3) (mul_le_mul_of_nonneg_left hs (by positivity: (0:ℝ) ≤ 720 / 46656)) (by positivity: 0 ≤ 720 / 46656 * √(16807:ℝ)) (by positivity: (0:ℝ) ≤ (4/3)^3)]
  have hlt:=lt_of_le_of_lt hle hb
  have hpl:=(Finset.mem_Icc.mp hm).2.trans_lt hb
  haveI: Fact p.Prime:=⟨hp⟩
  haveI: P.IsPrime:=hP.1
  haveI: P.LiesOver (span {(p: ℤ)}):=hP.2
  have h2:=hp.two_le
  have hd: ¬ p ∣ 7:= by interval_cases p <;> decide
  rw [IsCyclotomicExtension.Rat.inertiaDeg_eq_of_not_dvd (m:=7) p K P hd] at hlt
  have h4: p ≠ 4:= by rintro rfl; exact (by decide: ¬Nat.Prime 4) hp
  have hc: p = 2 ∨ p = 3:= by omega
  rcases hc with rfl | rfl
  · have ho: orderOf (2: ZMod 7) = 3:=orderOf_eq_prime (by decide) (by decide)
    norm_num at hlt
    rw [ho] at hlt; omega
  · have ho: 2 ≤ orderOf (3: ZMod 7):= by
      have hpos:=orderOf_pos_iff.mpr (show IsOfFinOrder (3: ZMod 7) from ⟨6,by decide,by decide⟩)
      have hn: orderOf (3: ZMod 7) ≠ 1:= by rw [Ne,orderOf_eq_one_iff]; decide
      omega
    norm_num at hlt
    have:=Nat.pow_le_pow_right (by decide: 0 < 3) ho
    omega
end SReg

open scoped NumberField
open NumberField SReg SReg.Cert.OneTable

local instance (p : ℕ) [NeZero p] : IsCyclotomicExtension {p} ℚ (CyclotomicField p ℚ) :=
  CyclotomicField.isCyclotomicExtension p ℚ

namespace SReg
lemma cm_field (p : ℕ) [hp : Fact p.Prime] (ho : p ≠ 2)
    (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K] :
    IsCMField K :=
  IsCyclotomicExtension.Rat.isCMField K (S := {p}) ⟨p, rfl, by have := hp.out.two_le; omega⟩

lemma rp483 (p : ℕ) [hp : Fact p.Prime] (ho : p ≠ 2) (hp3 : 3 < p)
    (hchk : StickTest.stickCheckAux p (p - 1) = true)
    (hr : IsPrincipalIdealRing (𝓞 (maximalRealSubfield (CyclotomicField p ℚ)))) :
    p ∈ RegularPrimes.regularPrimes := by
  letI : IsCMField (CyclotomicField p ℚ) := cm_field p ho _
  exact ⟨hp.out, StickTest.regular_of_real_pid p ho hr (StickTest.hstick_of_stickCheck hp3 hchk)⟩
end SReg

theorem SReg.regular11 : 11 ∈ RegularPrimes.regularPrimes := by
  letI : Fact (Nat.Prime 11) := ⟨by decide⟩
  exact rp483 11 (by decide) (by decide) rfl (rp480 _)

theorem SReg.regular13 : 13 ∈ RegularPrimes.regularPrimes := by
  letI : Fact (Nat.Prime 13) := ⟨by decide⟩
  exact rp483 13 (by decide) (by decide) rfl (rp482 _)

theorem SReg.regular17 : 17 ∈ RegularPrimes.regularPrimes := by
  letI : Fact (Nat.Prime 17) := ⟨by decide⟩
  let K := CyclotomicField 17 ℚ
  letI : IsCMField K := cm_field 17 (by decide) K
  exact rp483 17 (by decide) (by decide) rfl (pid K rows17 all17 (rp477 K _ (Algebra.IsQuadraticExtension.finrank_eq_two _ _)) cover17)

theorem SReg.regular19 : 19 ∈ RegularPrimes.regularPrimes := by
  letI : Fact (Nat.Prime 19) := ⟨by decide⟩
  let K := CyclotomicField 19 ℚ
  letI : IsCMField K := cm_field 19 (by decide) K
  exact rp483 19 (by decide) (by decide) rfl (pid K rows19 all19 (rp478 K _ (Algebra.IsQuadraticExtension.finrank_eq_two _ _)) cover19)

theorem SReg.regular23 : 23 ∈ RegularPrimes.regularPrimes := by
  letI : Fact (Nat.Prime 23) := ⟨by decide⟩
  let K := CyclotomicField 23 ℚ
  letI : IsCMField K := cm_field 23 (by decide) K
  exact rp483 23 (by decide) (by decide) rfl (pid K rows23 all23 (rp386 K _ (Algebra.IsQuadraticExtension.finrank_eq_two _ _)) cover23)

theorem SReg.regular29 : 29 ∈ RegularPrimes.regularPrimes := by
  letI : Fact (Nat.Prime 29) := ⟨by decide⟩
  let K := CyclotomicField 29 ℚ
  letI : IsCMField K := cm_field 29 (by decide) K
  exact rp483 29 (by decide) (by decide) rfl (pid K rows29 all29 (rp387 K _ (Algebra.IsQuadraticExtension.finrank_eq_two _ _)) cover29)

theorem SReg.regular31 : 31 ∈ RegularPrimes.regularPrimes := by
  letI : Fact (Nat.Prime 31) := ⟨by decide⟩
  let K := CyclotomicField 31 ℚ
  letI : IsCMField K := cm_field 31 (by decide) K
  exact rp483 31 (by decide) (by decide) rfl (pid K rows31 all31 (rp476 K _ (Algebra.IsQuadraticExtension.finrank_eq_two _ _)) cover31)

theorem OMA.solution : type_of% @RegularPrimes.small_regular_primes := by
  intro p hp
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact SReg.two
  · exact SReg.three
  · exact SReg.five
  · exact SReg.seven
  · exact SReg.regular11
  · exact SReg.regular13
  · exact SReg.regular17
  · exact SReg.regular19
  · exact SReg.regular23
  · exact SReg.regular29
  · exact SReg.regular31
