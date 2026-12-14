import OMAReductions.R_Erdos985_erdos_985_R1_H2_R1_H2_R1_H1_R1
import Mathlib

/-!
# Prime primitive roots for group orders with three prime factors: a range check

For every prime p in the range with exactly three distinct primes dividing p - 1, a prime
q < p is found with q^((p-1)/s) % p ≠ 1 for each prime s dividing p - 1.

The kernel evaluates a closed Boolean checker block by block (32768 odd numbers each, 16384 where the primes are densest):
* a bitset sieve keeps every prime (only proper multiples are struck out);
* positions where three listed primes divide p - 1 are skipped (four prime factors);
* at each remaining position the 8192-smooth part of p - 1 is split off with a gcd, an
  untrusted product tree proposes its odd primes, and the checker verifies them: each is
  prime, they are increasing, they divide p - 1, and a power of twice their product is
  divisible by the smooth part. The cofactor is coprime to 8192!, hence 1 or prime;
* with exactly two odd primes found, the least suitable prime q among 48 candidates is
  tested by modular exponentiation; any other count contradicts the hypothesis.

The checker is written with raw `Nat` functions, which the kernel evaluates much faster
than the operator instances. The batches are `PLift` definitions so that the memory of
one kernel computation is released before the next, as in the merged proof of
OeisA111291.colton_conjecture.R1.H1
(https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/6799).
-/

open OMA.R_Erdos985_erdos_985_R1_H2_R1_H2_R1_H1_R1

namespace E985

/- Kernel-evaluated checker. Written with raw `Nat.*` functions: under Mathlib the operator
instances cost several times more kernel steps. -/

def cnd (c : Bool) (x y : Nat) : Nat := Bool.rec y x c
def cb (c : Bool) (x y : Bool) : Bool := Bool.rec y x c
def cl (c : Bool) (x y : List Nat) : List Nat := Bool.rec y x c

/-- product of lo, lo+1, ..., lo+2^k-1 -/
def prodR (k : Nat) : Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat) (fun lo => lo)
    (fun t prev lo => Nat.mul (prev lo) (prev (Nat.add lo (Nat.pow 2 t)))) k

/-- 8192! -/
def F : Nat := prodR 13 1
def F2 : Nat := Nat.mul F F
/-- 128! -/
def F7 : Nat := prodR 7 1

/-- bit r set iff r is prime, for r < 128 -/
def smallP : Nat := 170152392186162032610075049835446806700

def isP (r : Nat) : Bool :=
  cb (Nat.blt r 128) (Nat.beq (Nat.land (Nat.shiftRight smallP r) 1) 1)
    (cb (Nat.blt r 16384) (Nat.beq (Nat.gcd r F7) 1) false)

/-- q^e % p by two fixed 8-bit windows above a small head -/
def pw2 (q p e : Nat) : Nat :=
  Nat.mod (Nat.mul (Nat.pow (Nat.mod (Nat.mul (Nat.pow (Nat.mod (Nat.pow q (Nat.shiftRight e 16)) p) 256)
      (Nat.pow q (Nat.land (Nat.shiftRight e 8) 255))) p) 256) (Nat.pow q (Nat.land e 255))) p

/- Untrusted helpers: a packed table of the odd primes up to 9973 and a product tree over it.
Nothing is proved about them; their output is verified by `okL` and the smoothness test. -/

def lvl0 : Nat := 0x400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040019bd66ef9b766d59b2e6c99b0e6b39ab669f9a6e68f9a0e68199ee66f99a66659966653992e63f98ee63598a6627985660f982e60597e65f797865d9973e5cd96f65b196ae59f9676597964e58d9606573953e54b950e53d94c65279466513941e50193ee4f793d64df93764d9935e4cd932e4c592ee4b592be4a1926e48591fe47d91e646b919e45f9136443910643d90a6419905e40b90163f98fce3ef8f8e3dd8f563c98f163bf8ec63ad8e9e3958e3e3838dae3638d663538d463458cd63338cbe3298c9e30b8c263038bde2ed8b962e18b6e2bd8ade2a38a7e29d8a462878a1627f89d6273899e263893e24b88e623188ae225888621b883e209880e1fb87d61f187a61e587761d7871e1c186d61b386be1a1865e195861617d85ce15f856e159853e1498506135844e10d83fe0fb83be0ed839e0e383160c382e60b182ae0a1822607d81de0698196063817e051813604780ce02d80a6027807601b8045fff7fcdfeb7f9dfe17f4dfbb7ed5faf7e95f9d7e65f977e45f857dedf757d9df517d2df497ce5f1b7c3df0d7c05efd7bddeef7b8dedd7b2dec77b15ec17aedead7a85e957a3de8979c5e6d793de4d7925e3d78bde2b7895e17784de0b781de0177e5df57785ddb775ddc576dddb3769dda5767dd997655d89761dd7d75edd7575c5d69758dd5d754dd4b7505d3f74e5d35748dd21746dd0973e5cf37385cc972ddcb57295ca37265c8d722dc8171cdc55713dc4b7115c3d70cdc2d70adc277065c137025bf76fbdbd96f5dbd16f15bbf6e9db9d6e45b836dfdb736dadb656d65b556d3db476d05b3b6cddb316cbdb256c8db056bfdafb6bcdae36b5dad56b3dac96ae5ab16ab5aab6a9da936a25a8769f5a7b69ada696945a4d68fda3568bda2d688da21685da116815a0367f59ed676d9cf671d9b566c59ab66a59a36665997664d98165e595b6545949651593364c591b64558fd63d58eb63958df63658d763458c763058b962cd8ad629d89d626d88f621587f61f587761c5867615584d612584360ed83760d581d604d8075ffd7f55fcd7e95f857d55f2d7c95efd7b95ecd7a55e7d79b5e5578d5ded7775d8d75d5d057335c9d7235c3d7095be56f75bb56eb5b956e15b6d6d95b4d6cf5b0d6bd5ad56af5aa569f5a5d69359d566f59b5669595564f591563d58e5633589561b5865615584d60f582560757dd5d757355c557055bb56d559b565d591563d58355fd57d55ad567559555f5525543550553d54dd52b54a5525547d517544550b54154e7538d4d5532d4bd52dd4b1528549f526548d51d547151bd46b516544d511543b50cd42f508541b4ffd3f94fcd3ed4fad3df4f653d54f0d3bb4ebd39f4e753934e4538b4e1d3814ded36d4da53674d753574d3d3494d153434cdd32d4c9d3194c353074bf52df4b452cd4b052bf4ae52b54acd2af4a5d28f49f527949cd271497d253491d24148dd23148ad229488d21f487520d47ed1f547bd1e7475d1d147151c346ad1a746951a1466d18d460d18145bd169458d15f4565147451513944b5127445510b44150fd43cd0f1439d0c943050bb42c50af42950a342750934245087421507b41e507341a505140fd03d40e502b4095021407d00f400cffd3fecfef3fa4fd93f4cfd13eecfb53eccfad3e9cfa33e84f953dfcf6b3d9cf5b3d64f533d3cf4d3d1cf433cc4f293c94f173c34f0b3c1cef93bbceed3b6ced53b44ec33ae4eb73ac4e9b3a54e8f3a1ce7d39d4e7139ace5d3964e57392ce3b38d4e2f389ce213874e173824dff37f4df3379cde5376cdd5374cdcd3724dc736f4db736acda33634d8b361cd853604d7935a4d55353cd3f34f4d2d34acd21347cd13343cd033404cfb33dccf133acce5338ccc732eccb932d4cb33274c953244c89320cc7731ccc6d3184c5f316cc4130c4c2f3094c11302cc072fecbf52fa4be12f74bcf2f2cbc32ee4bb72e6cb992e4cb8d2e24b7b2dbcb652d74b572d44b472cfcb2d2ca4b232c6cb152c44b032bccaf12bb4ae72b94ad92b3cac12af4ab52aacaa92a7ca992a5ca932a2ca852a04a7f29eca7529bca67298ca61295ca4928f4a3928c4a21287ca1327f49f727d49ef27ac9e327649c726b49a9268c99b263c989261497725c496b257c959255494f2534949250c93524bc92b2494923247490724148f923d48ef23a48e123748db232c8c322fc8bd22b48a5227c89b220c87121a485f2174859214c851210483f20cc829209c8232084815203c8051fdc7ed1fac7e11f6c7d31f3c7cd1f247c31eec7b51e7c79d1e3478b1de47731db47611d5c7551d4474f1d2c7451cdc7271c7c7131c246fd1bec6f71bc46df1b646d31b346c51aec6b91ab46a31a8469d1a1468319fc679199465b19546531934649191c64118f462f18ac623187c617184460d181c5fb17cc5e7176c5d517445cf172c5c916fc5b316b45ab169c59f1664595164c58f1604577159455d155c55114bc529149c51b145c515144450b142450313fc4fd13ac4e113544cf13344c713044bd12c44a9128c49d124c48b120447f11a44631174455113c449111444310fc42d109c425106c419103c409101c3fd0fec3f50fc43e50f7c3d70f443cb0f1c3b90ecc3ad0ea43a10e5c38f0e2c3770dcc3710db435f0d6c3590d543470cf433b0cdc3350cac3290c743130c143010be42f50bbc2e70b8c2dd0b5c2cf0b142bd0acc2ab0a942a10a542930a342870a0c28109dc26b09a4265097c259095c251092c24108ec23908cc22d088c21d082c20907f41f707cc1eb079c1df074c1cf07341c907041bb06dc1b106bc1a5068c199064418d061417f05ec17505bc167058415d056c151052c13d04e413704cc125046c119045410f043410704040fb03c40ef03a40e5038c0df034c0c703140c102fc0b502cc0ad029c0a30274097025408b022408301fc07101b406b019c0650184059014c04f0124047010c03d00ec03500bc02b00a4025007c01d005c013004400d002c0070014003

def leaf (i : Nat) : Nat := Nat.land (Nat.shiftRight lvl0 (Nat.mul 14 i)) 16383

def lvl (k : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) lvl0
    (fun t prev =>
      Nat.rec (motive := fun _ => Nat → Nat)
        (fun j => Nat.shiftLeft (Nat.mul
            (Nat.land (Nat.shiftRight prev (Nat.mul (Nat.mul 14 (Nat.pow 2 t)) (Nat.mul 2 j))) (Nat.sub (Nat.pow 2 (Nat.mul 14 (Nat.pow 2 t))) 1))
            (Nat.land (Nat.shiftRight prev (Nat.mul (Nat.mul 14 (Nat.pow 2 t)) (Nat.add (Nat.mul 2 j) 1))) (Nat.sub (Nat.pow 2 (Nat.mul 14 (Nat.pow 2 t))) 1)))
          (Nat.mul (Nat.mul 28 (Nat.pow 2 t)) j))
        (fun s pr j => Nat.lor (pr j) (pr (Nat.add j (Nat.pow 2 s)))) (Nat.sub 10 t) 0) k

def node (k j : Nat) : Nat :=
  Nat.land (Nat.shiftRight (lvl k) (Nat.mul (Nat.mul 14 (Nat.pow 2 k)) j)) (Nat.sub (Nat.pow 2 (Nat.mul 14 (Nat.pow 2 k))) 1)

/-- primes of h below node (k, j), ascending, consed onto acc (right subtree first) -/
def desc (k : Nat) : Nat → Nat → List Nat → List Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → List Nat → List Nat)
    (fun _ h acc => cl (Nat.beq h 1) acc (h :: acc))
    (fun t prev j h acc =>
      cl (Nat.beq h 1) acc <|
      cl (Nat.blt h (Nat.pow (leaf (Nat.mul j (Nat.pow 2 (Nat.succ t)))) 2)) (h :: acc) <|
      prev (Nat.mul 2 j) (Nat.gcd h (node t (Nat.mul 2 j)))
        (prev (Nat.add (Nat.mul 2 j) 1) (Nat.div h (Nat.gcd h (node t (Nat.mul 2 j)))) acc)) k

def hit (n a : Nat) (l : List Nat) : List Nat := cl (Nat.beq (Nat.mod n a) 0) (a :: l) l

def lenL (l : List Nat) : Nat := List.rec (motive := fun _ => Nat) 0 (fun _ _ r => Nat.succ r) l
def prodL (l : List Nat) : Nat := List.rec (motive := fun _ => Nat) 1 (fun a _ r => Nat.mul a r) l
def allL (f : Nat → Bool) (l : List Nat) : Bool :=
  List.rec (motive := fun _ => Bool) true (fun a _ r => cb (f a) r false) l

/-- candidate list of the odd primes up to 8192 dividing n, where G = gcd n F2 and c = n / G -/
def mkL (n G c : Nat) : List Nat :=
  let g := Nat.gcd G (lvl 11)
  cl (Nat.beq g 1) [] <|
  cl (isP g) [g] <|
  let l0 := hit n 3 (hit n 5 (hit n 7 (hit n 11 (hit n 13 []))))
  let g1 := Nat.div g (Nat.gcd g 15015)
  cl (Nat.beq g1 1) l0 <|
  cl (Nat.ble 4 (Nat.add (lenL l0) (cnd (Nat.beq c 1) 0 1))) l0 <|
  hit n 3 (hit n 5 (hit n 7 (hit n 11 (hit n 13 (cl (isP g1) [g1] (desc 11 0 g1 []))))))

/-- every entry exceeds the previous one, is prime, at most 8192, and divides n -/
def okL (n : Nat) (l : List Nat) : Nat → Bool :=
  List.rec (motive := fun _ => Nat → Bool) (fun _ => true)
    (fun a _ r prev => cb (Nat.blt prev a) (cb (isP a) (cb (Nat.ble a 8192)
      (cb (Nat.beq (Nat.mod n a) 0) (r a) false) false) false) false) l

/-- (q, mask): bit (p % 4q) of mask (p % 8 for q = 2) says q is a nonresidue mod p. Only a filter. -/
def qtab : List (Nat × Nat) := [(2, 40), (3, 160), (5, 139400), (7, 8562720), (11, 2201852485640), (13, 178269062727840), (17, 48566856454980503720), (19, 636457859002549676160), (23, 773752704633586811370864680), (29, 10428526391642855642537310527588360), (31, 168962653629862766752183363966738560), (37, 11208263978789742050875626399182490706812960), (41, 3120900306015015551470619599825370837757740099720), (43, 190178629034387536250034270701686021584875025369120), (47, 64412706901635155465762351956796064396095654001912062120), (53, 1028456878795623226613261994014555211625604678529027296348078120), (59, 14683272417805431540829277648848242730813104572410041776627095140081800), (61, 234891975473745504694312800371507229631552199731408497517945382441715840), (67, 14894718657851845745002387165806128496940491543355649175405500425371387324571680), (71, 3890392112782841718332257254651075554242495915546321345678464194399798324816754941960), (73, 315991050745008128604025603299083391260770533297562912112912720848703585523671016581280), (79, 66474540471973262302869169018427016763029144767550408285806026353466381736987780920778557440), (83, 1440724367950550524330511316642323249245258611883996294048767166538208575652926460891394114104338600), (89, 19517434607330610913366973793190879209266401418297702405353752221849597308428368870144807660803117218832520), (97, 24728839393072056763084761346280577290863422173293673081824050023098418893724379120661426016557817847264239199887520), (101, 5508716068387156079913806705935457720335000984290761799642827658758757224940563160591103691447166073560890865472040372360), (103, 413509239954089432843234943772338961446417778160524459491762768442446253584446552592610543420450089627962801765051231928480), (107, 108652899488242407943723461938928681130475421900731644380485020232360301917533228955717405370687723661226385660150815288776591400), (109, 110020889351665001930339818385106173712017430144712534629380390558013832006456607398501812778695111873076210352347498126728898560), (113, 1817214759308235137982288292578443199666032321878552062159070494561004437316839855894895023583979359608468214625842756814992466730680360), (127, 26623472461604119971741927173309893143077523822272818888119915578062839329893215651431750937948001538971774229524118450622510386936997372982017900709920), (131, 7322758613309054560536250753437515665829254619046523737311879126506605823144376828692077164762631082098210127030233838791667980580210902158862294681634637960), (137, 144078272598740702673125648892315307597344949929017616042706656430111120468094251985148850448437150166083501288113804624952142772642104682076623815628297520554188840), (139, 1959839465910444374991865960785186510423509874248971716403896439106527282060371116566657425824340806218056733706461520765401316458315644420439254464794319590420252800), (149, 32584452925589910968509933253717013722320561410692197914060658872071913121552611146632387489096008042527474427333747091454139481747303429840367298124473253067735639514434475436040), (151, 40649284947270893936602358090152707524574103042224228694386569884773432300973577581455837671006678453911408876586883962282516351023320291358942637612032175468322239593470317045760), (157, 43545483201003620487306398286293260293660373497347868053026812512881566918256298260175483463428037184575542437504897368171302311856308522412362355059428373753659523661841664212560617963680), (163, 586986536236261805376454001447415663948077382899548072904950751922299467826330530765075864960147522389866815095321906823907527862522892689559273605147349403976011524436664155380013824916225957920), (167, 201689960612150308935954156612022951994937601760981643856456240331541678190105275737970357838285308693221548705924350709931492051974024911121466130680594857661312349481340164667588154580647367831857320), (173, 3381287796276733560045139904675669074353051280116947236007646964880173803271023538758801001598059995040021940940342585426878424669216907781164904199338795877037800661998844771424982144595363541961069931661480), (179, 43102378245939865090640160302810698244150782815582990492089967343820483649037839223932808592706021681040721128445334698426395001499982769871195079938992563450667460006073936200943649073060800335985400629607558316040), (181, 690350799695057458228226752543411069623870527918514290837386573360442061135399745050246449123371636739159275641885661339871483882249084463915455625924916386679067123599797555793566222852764650822957489401210090422400), (191, 12132067541084167582370610657462959989949148438742694494036094319535789524651866224187093208399917065926254605079740243313130327910659220049944423947372161953020186153861814249162955146328581803525521461610027221901349767436337160), (193, 792415366702592313830096964032348006676064229757886192482311778753374631652195356615344478053999912729319446322706218365753073385306857604561268205176479805733163828961949119272745785261058427794920137121874380274759418580650600480), (197, 255371385159943604662472681526473231038374648255498280911584399122382093120522686569555357192565866629765779078399731309894022556597263313787204809726861571636249307899133116647844094610464232988565606358433267977127269350717943550453800), (199, 3259294591718529117445778042341981853894051147750554126399625580642331004507474476363069001080263249509295169274081315516669394023530445277406873500270097191208966169692190081125694396562802971784747262739101962219953304290339128543936640), (211, 58396747242425909969816120235542085680677178711171735262765852934597719790805293412028149716091419860567384882224458243935309956866326955723331545195253767658862696173193631778480590942522286649674850819661076303080602015064841731737306568223770675200), (223, 1294898516873897768025875720802939741061608112602743341597861581130969521682921730408171556447627664191026934430643075056433888039991897333389396747551670315043575009856851418496486928695993842785017418289483651214314640817966479439328725639150628338001398014801387680)]

def tests (q p n c : Nat) (l : List Nat) : Bool :=
  cb (allL (fun s => cb (Nat.beq (pw2 q p (Nat.div n s)) 1) false true) l)
    (cb (cb (Nat.beq c 1) true (cb (Nat.beq (pw2 q p (Nat.div n c)) 1) false true))
      (cb (Nat.beq (pw2 q p (Nat.div n 2)) 1) false true) false) false

def searchL (p n c : Nat) (l : List Nat) (tab : List (Nat × Nat)) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun qm _ rest =>
      cb (Nat.beq (Nat.land (Nat.shiftRight qm.2 (Nat.mod p (cnd (Nat.beq qm.1 2) 8 (Nat.mul 4 qm.1)))) 1) 0) rest <|
      cb (cb (Nat.blt qm.1 p) (tests qm.1 p n c l) false) true rest) tab

def search (p n c : Nat) (l : List Nat) : Bool := searchL p n c l qtab

/-- 0: check failed. 1: at most two prime factors. 2: witness found. 3: at least four. -/
def posG (p n G c : Nat) (l : List Nat) : Nat :=
  cnd (cb (Nat.beq c 1) true (Nat.beq (Nat.gcd c F) 1))
    (cnd (okL n l 2)
      (cnd (Nat.ble 4 (Nat.add (lenL l) (cnd (Nat.beq c 1) 0 1))) 3
        (cnd (Nat.beq (Nat.mod (Nat.pow (Nat.mul 2 (prodL l)) 27) G) 0)
          (cnd (Nat.beq (Nat.add (lenL l) (cnd (Nat.beq c 1) 0 1)) 3) (cnd (search p n c l) 2 0) 1) 0)) 0) 0

/-- b2: at least two entries of `lst` divide p - 1 -/
def pos (p : Nat) (b2 : Bool) : Nat :=
  cnd (cb b2 (cb (Nat.beq (Nat.div (Nat.sub p 1) (Nat.gcd (Nat.sub p 1) F2)) 1) false
        (Nat.beq (Nat.gcd (Nat.div (Nat.sub p 1) (Nat.gcd (Nat.sub p 1) F2)) F) 1)) false) 3 <|
  posG p (Nat.sub p 1) (Nat.gcd (Nat.sub p 1) F2) (Nat.div (Nat.sub p 1) (Nat.gcd (Nat.sub p 1) F2))
    (mkL (Nat.sub p 1) (Nat.gcd (Nat.sub p 1) F2) (Nat.div (Nat.sub p 1) (Nat.gcd (Nat.sub p 1) F2)))

/- Sieve: bit i of the block stands for lo + 2i. -/

/-- 2^f copies of a 1 bit spaced by d -/
def dblF (d f : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) 1
    (fun t prev => Nat.lor prev (Nat.shiftLeft prev (Nat.mul d (Nat.pow 2 t)))) f

/-- copies of a 1 bit spaced by d, enough to pass N -/
def dbl (d N : Nat) : Nat := dblF d (Nat.succ (Nat.log2 (Nat.div N d)))

/-- bits i with d ∣ lo+2i and 3d ≤ lo+2i -/
def cmask (lo N d : Nat) : Nat :=
  let k0 := Nat.max 3 (Nat.div (Nat.sub (Nat.add lo d) 1) d)
  let st := Nat.div (Nat.sub (Nat.mul d (Nat.add k0 (Nat.sub 1 (Nat.mod k0 2)))) lo) 2
  cnd (cb (Nat.ble 2 d) (cb (Nat.beq (Nat.mod (Nat.add lo (Nat.mul 2 st)) d) 0)
        (Nat.ble (Nat.mul 3 d) (Nat.add lo (Nat.mul 2 st))) false) false)
    (Nat.shiftLeft (dbl d N) st) 0

def comp (lo N : Nat) (k : Nat) : Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat)
    (fun j => cnd (Nat.ble (Nat.add lo (Nat.mul 2 N)) (Nat.mul (leaf j) (leaf j))) 0 (cmask lo N (leaf j)))
    (fun t prev j => Nat.lor (prev j) (prev (Nat.add j (Nat.pow 2 t)))) k

def live (lo N : Nat) : Nat :=
  Nat.xor (Nat.sub (Nat.pow 2 N) 1) (Nat.land (Nat.sub (Nat.pow 2 N) 1) (comp lo N 11 0))

/-- the odd primes up to 8192 -/
def lst : List Nat := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129, 2131, 2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239, 2243, 2251, 2267, 2269, 2273, 2281, 2287, 2293, 2297, 2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357, 2371, 2377, 2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423, 2437, 2441, 2447, 2459, 2467, 2473, 2477, 2503, 2521, 2531, 2539, 2543, 2549, 2551, 2557, 2579, 2591, 2593, 2609, 2617, 2621, 2633, 2647, 2657, 2659, 2663, 2671, 2677, 2683, 2687, 2689, 2693, 2699, 2707, 2711, 2713, 2719, 2729, 2731, 2741, 2749, 2753, 2767, 2777, 2789, 2791, 2797, 2801, 2803, 2819, 2833, 2837, 2843, 2851, 2857, 2861, 2879, 2887, 2897, 2903, 2909, 2917, 2927, 2939, 2953, 2957, 2963, 2969, 2971, 2999, 3001, 3011, 3019, 3023, 3037, 3041, 3049, 3061, 3067, 3079, 3083, 3089, 3109, 3119, 3121, 3137, 3163, 3167, 3169, 3181, 3187, 3191, 3203, 3209, 3217, 3221, 3229, 3251, 3253, 3257, 3259, 3271, 3299, 3301, 3307, 3313, 3319, 3323, 3329, 3331, 3343, 3347, 3359, 3361, 3371, 3373, 3389, 3391, 3407, 3413, 3433, 3449, 3457, 3461, 3463, 3467, 3469, 3491, 3499, 3511, 3517, 3527, 3529, 3533, 3539, 3541, 3547, 3557, 3559, 3571, 3581, 3583, 3593, 3607, 3613, 3617, 3623, 3631, 3637, 3643, 3659, 3671, 3673, 3677, 3691, 3697, 3701, 3709, 3719, 3727, 3733, 3739, 3761, 3767, 3769, 3779, 3793, 3797, 3803, 3821, 3823, 3833, 3847, 3851, 3853, 3863, 3877, 3881, 3889, 3907, 3911, 3917, 3919, 3923, 3929, 3931, 3943, 3947, 3967, 3989, 4001, 4003, 4007, 4013, 4019, 4021, 4027, 4049, 4051, 4057, 4073, 4079, 4091, 4093, 4099, 4111, 4127, 4129, 4133, 4139, 4153, 4157, 4159, 4177, 4201, 4211, 4217, 4219, 4229, 4231, 4241, 4243, 4253, 4259, 4261, 4271, 4273, 4283, 4289, 4297, 4327, 4337, 4339, 4349, 4357, 4363, 4373, 4391, 4397, 4409, 4421, 4423, 4441, 4447, 4451, 4457, 4463, 4481, 4483, 4493, 4507, 4513, 4517, 4519, 4523, 4547, 4549, 4561, 4567, 4583, 4591, 4597, 4603, 4621, 4637, 4639, 4643, 4649, 4651, 4657, 4663, 4673, 4679, 4691, 4703, 4721, 4723, 4729, 4733, 4751, 4759, 4783, 4787, 4789, 4793, 4799, 4801, 4813, 4817, 4831, 4861, 4871, 4877, 4889, 4903, 4909, 4919, 4931, 4933, 4937, 4943, 4951, 4957, 4967, 4969, 4973, 4987, 4993, 4999, 5003, 5009, 5011, 5021, 5023, 5039, 5051, 5059, 5077, 5081, 5087, 5099, 5101, 5107, 5113, 5119, 5147, 5153, 5167, 5171, 5179, 5189, 5197, 5209, 5227, 5231, 5233, 5237, 5261, 5273, 5279, 5281, 5297, 5303, 5309, 5323, 5333, 5347, 5351, 5381, 5387, 5393, 5399, 5407, 5413, 5417, 5419, 5431, 5437, 5441, 5443, 5449, 5471, 5477, 5479, 5483, 5501, 5503, 5507, 5519, 5521, 5527, 5531, 5557, 5563, 5569, 5573, 5581, 5591, 5623, 5639, 5641, 5647, 5651, 5653, 5657, 5659, 5669, 5683, 5689, 5693, 5701, 5711, 5717, 5737, 5741, 5743, 5749, 5779, 5783, 5791, 5801, 5807, 5813, 5821, 5827, 5839, 5843, 5849, 5851, 5857, 5861, 5867, 5869, 5879, 5881, 5897, 5903, 5923, 5927, 5939, 5953, 5981, 5987, 6007, 6011, 6029, 6037, 6043, 6047, 6053, 6067, 6073, 6079, 6089, 6091, 6101, 6113, 6121, 6131, 6133, 6143, 6151, 6163, 6173, 6197, 6199, 6203, 6211, 6217, 6221, 6229, 6247, 6257, 6263, 6269, 6271, 6277, 6287, 6299, 6301, 6311, 6317, 6323, 6329, 6337, 6343, 6353, 6359, 6361, 6367, 6373, 6379, 6389, 6397, 6421, 6427, 6449, 6451, 6469, 6473, 6481, 6491, 6521, 6529, 6547, 6551, 6553, 6563, 6569, 6571, 6577, 6581, 6599, 6607, 6619, 6637, 6653, 6659, 6661, 6673, 6679, 6689, 6691, 6701, 6703, 6709, 6719, 6733, 6737, 6761, 6763, 6779, 6781, 6791, 6793, 6803, 6823, 6827, 6829, 6833, 6841, 6857, 6863, 6869, 6871, 6883, 6899, 6907, 6911, 6917, 6947, 6949, 6959, 6961, 6967, 6971, 6977, 6983, 6991, 6997, 7001, 7013, 7019, 7027, 7039, 7043, 7057, 7069, 7079, 7103, 7109, 7121, 7127, 7129, 7151, 7159, 7177, 7187, 7193, 7207, 7211, 7213, 7219, 7229, 7237, 7243, 7247, 7253, 7283, 7297, 7307, 7309, 7321, 7331, 7333, 7349, 7351, 7369, 7393, 7411, 7417, 7433, 7451, 7457, 7459, 7477, 7481, 7487, 7489, 7499, 7507, 7517, 7523, 7529, 7537, 7541, 7547, 7549, 7559, 7561, 7573, 7577, 7583, 7589, 7591, 7603, 7607, 7621, 7639, 7643, 7649, 7669, 7673, 7681, 7687, 7691, 7699, 7703, 7717, 7723, 7727, 7741, 7753, 7757, 7759, 7789, 7793, 7817, 7823, 7829, 7841, 7853, 7867, 7873, 7877, 7879, 7883, 7901, 7907, 7919, 7927, 7933, 7937, 7949, 7951, 7963, 7993, 8009, 8011, 8017, 8039, 8053, 8059, 8069, 8081, 8087, 8089, 8093, 8101, 8111, 8117, 8123, 8147, 8161, 8167, 8171, 8179, 8191]

/-- bits i with d ∣ lo+2i-1 -/
def nmask (lo N d : Nat) : Nat :=
  let st := Nat.mod (Nat.mul (Nat.mod (Nat.sub (Nat.add d 1) (Nat.mod lo d)) d) (Nat.div (Nat.add d 1) 2)) d
  cnd (Nat.beq (Nat.mod (Nat.sub (Nat.add lo (Nat.mul 2 st)) 1) d) 0) (Nat.shiftLeft (dbl d N) st) 0

/-- (c1, c2, c3): bit i of ck is set only if at least k entries of the list divide lo+2i-1 -/
def cnt (lo N : Nat) (l : List Nat) : Nat × Nat × Nat × Nat :=
  List.rec (motive := fun _ => Nat × Nat × Nat × Nat) (0, 0, 0, 0)
    (fun d _ r =>
      let m := nmask lo N d
      (Nat.lor r.1 m, Nat.lor r.2.1 (Nat.land r.1 m),
       Nat.lor r.2.2.1 (Nat.land r.2.1 m), Nat.lor r.2.2.2 (Nat.land r.2.2.1 m))) l

/- Walk over the set bits. -/

/-- field (2^j % 67) holds j, for j < 64 -/
def TAB : Nat := 396149110779787108614029586559158112080285533395306634756418023007914122025779591789683511094404809640091869111938734861513899206200881332224

def dec (w : Nat) : Nat :=
  Nat.land (Nat.shiftRight TAB (Nat.mul 7 (Nat.mod (Nat.sub w (Nat.land w (Nat.sub w 1))) 67))) 127

def wordIter (f : Nat → Bool) : Nat → Nat → Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Bool) (fun w _ => Nat.beq w 0)
    (fun _ prev w i => cb (Nat.beq w 0) true
      (cb (f (Nat.add i (dec w))) (prev (Nat.xor w (Nat.shiftLeft 1 (dec w))) i) false))

def walk (f : Nat → Bool) (k : Nat) : Nat → Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Bool)
    (fun mask i => wordIter f 64 mask i)
    (fun t prev mask i => cb (Nat.beq mask 0) true
      (cb (prev (Nat.land mask (Nat.sub (Nat.pow 2 (Nat.mul 64 (Nat.pow 2 t))) 1)) i)
        (prev (Nat.shiftRight mask (Nat.mul 64 (Nat.pow 2 t))) (Nat.add i (Nat.mul 64 (Nat.pow 2 t)))) false)) k

/-- Walks the positions i < N (N ≤ 64 * 2^k) that survive the sieve and where fewer than three
entries of `lst` divide lo + 2i - 1, and requires `pos (lo + 2i) ≠ 0` at each. `block_sound` turns
this into: every prime lo + 2i < 10^8 with i < N and three prime factors of lo + 2i - 1 has a
prime witness q < lo + 2i. -/
def blockOK (lo N k : Nat) : Bool :=
  walk (fun i => cb (Nat.beq (pos (Nat.add lo (Nat.mul 2 i))
      (Nat.beq (Nat.land (Nat.shiftRight (cnt lo N lst).2.2.1 i) 1) 1)) 0) false true) k
    (Nat.land (live lo N) (Nat.xor (Nat.sub (Nat.pow 2 N) 1) (Nat.land (Nat.sub (Nat.pow 2 N) 1) (cnt lo N lst).2.2.2))) 0

end E985

namespace E985

/- Soundness of the checker. -/

theorem cnd_eq (c : Bool) (x y : Nat) : cnd c x y = if c = true then x else y := by cases c <;> rfl
theorem cb_eq (c x y : Bool) : cb c x y = if c = true then x else y := by cases c <;> rfl
theorem cl_eq (c : Bool) (x y : List Nat) : cl c x y = if c = true then x else y := by cases c <;> rfl
theorem rdiv (a b : Nat) : Nat.div a b = a / b := rfl
theorem rmod (a b : Nat) : Nat.mod a b = a % b := rfl
theorem rshl (a b : Nat) : Nat.shiftLeft a b = a <<< b := rfl
theorem rbeq (a b : Nat) : (Nat.beq a b = true) = (a = b) :=
  propext ⟨Nat.eq_of_beq_eq_true, fun h => h ▸ Nat.beq_refl a⟩

theorem prodR_dvd (k lo d : Nat) (h1 : lo ≤ d) (h2 : d < lo + 2^k) : d ∣ prodR k lo := by
  induction k generalizing lo with
  | zero =>
    have : d = lo := by simp at h2; omega
    subst this
    exact dvd_rfl
  | succ k ih =>
    change d ∣ prodR k lo * prodR k (lo + 2^k)
    by_cases h : d < lo + 2^k
    · exact dvd_mul_of_dvd_left (ih lo h1 h) _
    · exact dvd_mul_of_dvd_right (ih (lo + 2^k) (by omega) (by rw [pow_succ] at h2; omega)) _

theorem dvd_F {d : Nat} (h1 : 1 ≤ d) (h2 : d ≤ 8192) : d ∣ F :=
  prodR_dvd 13 1 d h1 (by norm_num; omega)

theorem dvd_F7 {d : Nat} (h1 : 1 ≤ d) (h2 : d ≤ 128) : d ∣ F7 :=
  prodR_dvd 7 1 d h1 (by norm_num; omega)

theorem smallP_sound : ∀ r : Fin 128, Nat.land (Nat.shiftRight smallP r) 1 = 1 → Nat.Prime r := by
  decide +kernel

theorem isP_sound {r : Nat} (h : isP r = true) : r.Prime := by
  unfold isP at h
  rw [cb_eq, cb_eq] at h
  split at h
  · next hlt =>
    rw [Nat.blt_eq] at hlt
    rw [rbeq] at h
    exact smallP_sound ⟨r, hlt⟩ h
  · next hge =>
    rw [Nat.blt_eq] at hge
    split at h
    · next hlt =>
      rw [Nat.blt_eq] at hlt
      rw [rbeq] at h
      by_contra hnp
      have hr : 0 < r := by omega
      have hm := Nat.minFac_sq_le_self hr hnp
      have hmp : r.minFac.Prime := Nat.minFac_prime (by omega)
      have hm128 : r.minFac ≤ 128 := by
        by_contra hc
        have : 129 ≤ r.minFac := by omega
        nlinarith
      have hd : r.minFac ∣ Nat.gcd r F7 := Nat.dvd_gcd (Nat.minFac_dvd r) (dvd_F7 hmp.one_lt.le hm128)
      rw [h] at hd
      exact hmp.one_lt.ne' (Nat.dvd_one.mp hd)
    · exact absurd h (by simp)

theorem pw2_eq (q p e : Nat) : pw2 q p e = q^e % p := by
  have ha : Nat.shiftRight e 16 = e / 65536 := by
    rw [Nat.shiftRight_eq, Nat.shiftRight_eq_div_pow]
  have hb : Nat.land (Nat.shiftRight e 8) 255 = e / 256 % 256 := by
    rw [Nat.shiftRight_eq, Nat.shiftRight_eq_div_pow, Nat.land_eq]
    exact Nat.and_two_pow_sub_one_eq_mod _ 8
  have hc : Nat.land e 255 = e % 256 := by
    rw [Nat.land_eq]
    exact Nat.and_two_pow_sub_one_eq_mod _ 8
  unfold pw2
  rw [ha, hb, hc]
  simp only [rmod, Nat.mul_eq, Nat.pow_eq]
  have he : e = (e / 65536 * 256 + e / 256 % 256) * 256 + e % 256 := by omega
  have hq : q^e = ((q^(e / 65536))^256 * q^(e / 256 % 256))^256 * q^(e % 256) := by
    conv_lhs => rw [he]
    ring
  rw [hq]
  have h1 : (q ^ (e / 65536) % p) ^ 256 * q ^ (e / 256 % 256) ≡
      (q ^ (e / 65536)) ^ 256 * q ^ (e / 256 % 256) [MOD p] :=
    ((Nat.mod_modEq _ _).pow 256).mul_right _
  have h2 : ((q ^ (e / 65536) % p) ^ 256 * q ^ (e / 256 % 256) % p) ^ 256 * q ^ (e % 256) ≡
      ((q ^ (e / 65536)) ^ 256 * q ^ (e / 256 % 256)) ^ 256 * q ^ (e % 256) [MOD p] :=
    (((Nat.mod_modEq _ _).trans h1).pow 256).mul_right _
  exact h2

theorem lenL_eq (l : List Nat) : lenL l = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => change Nat.succ (lenL l) = _; rw [ih]; rfl

theorem prodL_eq (l : List Nat) : prodL l = l.prod := by
  induction l with
  | nil => rfl
  | cons a l ih => change a * prodL l = _; rw [ih, List.prod_cons]

theorem allL_spec (f : Nat → Bool) (l : List Nat) (h : allL f l = true) : ∀ a ∈ l, f a = true := by
  induction l with
  | nil => simp
  | cons a l ih =>
    change cb (f a) (allL f l) false = true at h
    rw [cb_eq] at h
    split at h
    · next hf =>
      intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact hf
      · exact ih h b hb
    · exact absurd h (by simp)

theorem okL_spec (n : Nat) (l : List Nat) (prev : Nat) (h : okL n l prev = true) :
    l.Pairwise (· < ·) ∧ ∀ a ∈ l, prev < a ∧ a.Prime ∧ a ≤ 8192 ∧ a ∣ n := by
  induction l generalizing prev with
  | nil => simp
  | cons a l ih =>
    change cb (Nat.blt prev a) (cb (isP a) (cb (Nat.ble a 8192)
      (cb (Nat.beq (Nat.mod n a) 0) (okL n l a) false) false) false) false = true at h
    simp only [cb_eq] at h
    split at h
    · next h1 =>
      split at h
      · next h2 =>
        split at h
        · next h3 =>
          split at h
          · next h4 =>
            rw [Nat.blt_eq] at h1
            rw [Nat.ble_eq] at h3
            rw [rbeq, rmod] at h4
            obtain ⟨hp, ha⟩ := ih a h
            refine ⟨List.pairwise_cons.mpr ⟨fun b hb => (ha b hb).1, hp⟩, ?_⟩
            intro b hb
            rcases List.mem_cons.mp hb with rfl | hb
            · exact ⟨h1, isP_sound h2, h3, Nat.dvd_of_mod_eq_zero h4⟩
            · obtain ⟨hb1, hb2⟩ := ha b hb
              exact ⟨by omega, hb2⟩
          · exact absurd h (by simp)
        · exact absurd h (by simp)
      · exact absurd h (by simp)
    · exact absurd h (by simp)

/-- the cofactor left after removing the 8192-smooth part is 1 or a prime above 8192 -/
theorem cof_prime {n c : Nat} (hn0 : n ≠ 0) (hn : n < 10^8) (h2 : 2 ∣ n) (hcn : c ∣ n) (hc0 : c ≠ 0)
    (hc1 : c ≠ 1) (hg : Nat.gcd c F = 1) : c.Prime ∧ 8192 < c :=
  cofactor_prime (fun _ h1 h2 => dvd_F h1 h2) hn0 hn h2 hcn hc0 hc1 hg

end E985

namespace E985

theorem ne_one_of_cb {x : Nat} (h : cb (Nat.beq x 1) false true = true) : x ≠ 1 := by
  rw [cb_eq] at h
  split at h
  · exact absurd h (by simp)
  · next hx => rwa [rbeq] at hx

theorem tests_spec {q p n c : Nat} {l : List Nat} (h : tests q p n c l = true) :
    (∀ s ∈ l, q^(n/s) % p ≠ 1) ∧ (c ≠ 1 → q^(n/c) % p ≠ 1) ∧ q^(n/2) % p ≠ 1 := by
  unfold tests at h
  rw [cb_eq] at h
  split at h
  · next h1 =>
    rw [cb_eq] at h
    split at h
    · next h2 =>
      refine ⟨?_, ?_, ?_⟩
      · intro s hs
        have := ne_one_of_cb (allL_spec _ l h1 s hs)
        rwa [pw2_eq, rdiv] at this
      · intro hc
        rw [cb_eq] at h2
        split at h2
        · next hc1 => rw [rbeq] at hc1; exact absurd hc1 hc
        · have := ne_one_of_cb h2
          rwa [pw2_eq, rdiv] at this
      · have := ne_one_of_cb h
        rwa [pw2_eq, rdiv] at this
    · exact absurd h (by simp)
  · exact absurd h (by simp)

theorem searchL_spec {p n c : Nat} {l : List Nat} (tab : List (Nat × Nat))
    (h : searchL p n c l tab = true) : ∃ qm ∈ tab, qm.1 < p ∧ tests qm.1 p n c l = true := by
  induction tab with
  | nil => exact absurd h (by simp [searchL])
  | cons qm tab ih =>
    change cb (Nat.beq (Nat.land (Nat.shiftRight qm.2 (Nat.mod p (cnd (Nat.beq qm.1 2) 8 (Nat.mul 4 qm.1)))) 1) 0)
      (searchL p n c l tab) (cb (cb (Nat.blt qm.1 p) (tests qm.1 p n c l) false) true (searchL p n c l tab)) = true at h
    have rest : searchL p n c l tab = true → ∃ qm' ∈ qm :: tab, qm'.1 < p ∧ tests qm'.1 p n c l = true := by
      intro hr
      obtain ⟨x, hx, hx2⟩ := ih hr
      exact ⟨x, List.mem_cons_of_mem _ hx, hx2⟩
    rw [cb_eq] at h
    split at h
    · exact rest h
    · rw [cb_eq] at h
      split at h
      · next h1 =>
        rw [cb_eq] at h1
        split at h1
        · next h2 =>
          rw [Nat.blt_eq] at h2
          exact ⟨qm, List.mem_cons_self, h2, h1⟩
        · exact absurd h1 (by simp)
      · exact rest h

theorem qtab_ok : qtab.all (fun qm => isP qm.1 && Nat.ble qm.1 223) = true := by decide +kernel

theorem qtab_prime {qm : Nat × Nat} (h : qm ∈ qtab) : qm.1.Prime ∧ qm.1 ≤ 223 := by
  have h1 := List.all_eq_true.mp qtab_ok qm h
  rw [Bool.and_eq_true, Nat.ble_eq] at h1
  exact ⟨isP_sound h1.1, h1.2⟩

theorem lst_ok : okL 0 lst 2 = true := by decide +kernel

theorem posG_sound {p n G c : Nat} {l : List Nat} (hp : p.Prime) (hlt : p < 10^8) (hn : n = p - 1)
    (hG : G = Nat.gcd n F2) (hc : c = n / G) (h : posG p n G c l ≠ 0)
    (h4 : n.primeFactors.card = 4) :
    ∃ q : Nat, q.Prime ∧ q ≤ 223 ∧ q < p ∧ ∀ s ∈ n.primeFactors, q^(n/s) % p ≠ 1 := by
  obtain ⟨hn0, h2⟩ := pred_even hp (hn ▸ h4)
  rw [← hn] at hn0 h2
  have hGn : G ∣ n := hG ▸ Nat.gcd_dvd_left n F2
  have hmul : n = G * c := by rw [hc, Nat.mul_div_cancel' hGn]
  have hc0 : c ≠ 0 := by rintro rfl; simp at hmul; exact hn0 hmul
  have hcn : c ∣ n := ⟨G, by rw [hmul, Nat.mul_comm]⟩
  unfold posG at h
  simp only [cnd_eq, rbeq, Nat.ble_eq, Nat.add_eq, Nat.mul_eq, Nat.pow_eq, rmod, lenL_eq, prodL_eq] at h
  split at h
  swap
  · exact absurd rfl h
  next hcc =>
  have hcp : c ≠ 1 → c.Prime ∧ 8192 < c := by
    intro hc1
    rw [cb_eq] at hcc
    split at hcc
    · next h' => rw [rbeq] at h'; exact absurd h' hc1
    · rw [rbeq] at hcc
      exact cof_prime hn0 (by omega) h2 hcn hc0 hc1 hcc
  generalize hk : l.length + (if c = 1 then 0 else 1) = k at h
  by_cases hok : okL n l 2 = true
  swap
  · rw [if_neg hok] at h; exact absurd rfl h
  rw [if_pos hok] at h
  obtain ⟨hpw, hel⟩ := okL_spec n l 2 hok
  -- the list of odd prime factors found, with the cofactor appended
  let l' : List Nat := if c = 1 then l else l ++ [c]
  have hlen : l'.length = l.length + (if c = 1 then 0 else 1) := by
    simp only [l']
    split <;> simp
  have hpw' : l'.Pairwise (· < ·) := by
    simp only [l']
    split
    · exact hpw
    · next hc1 =>
      refine List.pairwise_append.mpr ⟨hpw, List.pairwise_singleton _ _, ?_⟩
      intro a ha b hb
      rw [List.mem_singleton] at hb
      have := (hel a ha).2.2.1
      have := (hcp hc1).2
      omega
  have hel' : ∀ a ∈ l', 2 < a ∧ a.Prime ∧ a ∣ n := by
    intro a ha
    simp only [l'] at ha
    split at ha
    · exact ⟨(hel a ha).1, (hel a ha).2.1, (hel a ha).2.2.2⟩
    · next hc1 =>
      rcases List.mem_append.mp ha with ha | ha
      · exact ⟨(hel a ha).1, (hel a ha).2.1, (hel a ha).2.2.2⟩
      · rw [List.mem_singleton] at ha
        subst ha
        exact ⟨by have := (hcp hc1).2; omega, (hcp hc1).1, hcn⟩
  have hge := card_ge hn0 h2 l' hpw' hel'
  rw [hlen, h4, hk] at hge
  rw [if_neg (by omega : ¬ 4 ≤ k)] at h
  by_cases hcomp : (2 * l.prod) ^ 27 % G = 0
  swap
  · rw [if_neg hcomp] at h; exact absurd rfl h
  rw [if_pos hcomp] at h
  have hcase : ∀ t ∈ n.primeFactors, t = 2 ∨ t ∈ l ∨ (c ≠ 1 ∧ t = c) := by
    intro t ht
    obtain ⟨htp, htn, _⟩ := Nat.mem_primeFactors.mp ht
    exact factor_cases l hmul (fun a ha => (hel a ha).2.1) (fun hc1 => (hcp hc1).1) hcomp htp htn
  by_cases hk3 : k = 3
  · rw [if_pos hk3] at h
    by_cases hs : search p n c l = true
    swap
    · rw [if_neg hs] at h; exact absurd rfl h
    obtain ⟨qm, hqm, hqp, ht⟩ := searchL_spec qtab hs
    obtain ⟨t1, t2, t3⟩ := tests_spec ht
    refine ⟨qm.1, (qtab_prime hqm).1, (qtab_prime hqm).2, hqp, ?_⟩
    intro s hs
    rcases hcase s hs with rfl | hsl | ⟨hc1, rfl⟩
    · exact t3
    · exact t1 s hsl
    · exact t2 hc1
  · -- at most two prime factors: impossible
    exfalso
    have hsub : n.primeFactors ⊆ (2 :: l').toFinset := by
      intro t ht
      rw [List.mem_toFinset]
      rcases hcase t ht with rfl | hsl | ⟨hc1, rfl⟩
      · exact List.mem_cons_self
      · refine List.mem_cons_of_mem _ ?_
        simp only [l']
        split
        · exact hsl
        · exact List.mem_append_left _ hsl
      · refine List.mem_cons_of_mem _ ?_
        simp only [l', if_neg hc1]
        exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
    have hle := (Finset.card_le_card hsub).trans (List.toFinset_card_le _)
    rw [h4, List.length_cons, hlen, hk] at hle
    omega

theorem pos_sound {p : Nat} {b3 : Bool} (hp : p.Prime) (hlt : p < 10^8)
    (hb3 : b3 = true → 3 ≤ (lst.filter (fun d => decide (d ∣ p - 1))).length)
    (h : pos p b3 ≠ 0) (h4 : (p-1).primeFactors.card = 4) :
    ∃ q : Nat, q.Prime ∧ q ≤ 223 ∧ q < p ∧ ∀ s ∈ (p-1).primeFactors, q^((p-1)/s) % p ≠ 1 := by
  unfold pos at h
  rw [cnd_eq] at h
  split at h
  · next hb =>
    exfalso
    obtain ⟨hn0, h2⟩ := pred_even hp h4
    simp only [cb_eq, rdiv, Nat.sub_eq] at hb
    split at hb
    swap
    · exact absurd hb (by simp)
    next hbt =>
    split at hb
    · exact absurd hb (by simp)
    next hc1 =>
    rw [rbeq] at hc1 hb
    have hGn : Nat.gcd (p-1) F2 ∣ p - 1 := Nat.gcd_dvd_left _ _
    have hcn : (p - 1) / Nat.gcd (p-1) F2 ∣ p - 1 := Nat.div_dvd_of_dvd hGn
    have hc0 : (p - 1) / Nat.gcd (p-1) F2 ≠ 0 := by
      intro h0
      have := Nat.mul_div_cancel' hGn
      rw [h0] at this
      simp at this
      exact hn0 this.symm
    obtain ⟨hcp, hcb⟩ := cof_prime hn0 (by omega) h2 hcn hc0 hc1 hb
    obtain ⟨hpw, hel⟩ := okL_spec 0 lst 2 lst_ok
    have hge := card_ge hn0 h2 (lst.filter (fun d => decide (d ∣ p - 1)) ++ [(p - 1) / Nat.gcd (p-1) F2])
      (List.pairwise_append.mpr ⟨hpw.filter _, List.pairwise_singleton _ _, by
        intro a ha b hb'
        rw [List.mem_singleton] at hb'
        have := (hel a (List.mem_filter.mp ha).1).2.2.1
        omega⟩)
      (by
        intro a ha
        rcases List.mem_append.mp ha with ha | ha
        · obtain ⟨ha1, ha2⟩ := List.mem_filter.mp ha
          exact ⟨(hel a ha1).1, (hel a ha1).2.1, of_decide_eq_true ha2⟩
        · rw [List.mem_singleton] at ha
          subst ha
          exact ⟨by omega, hcp, hcn⟩)
    have := hb3 hbt
    rw [List.length_append, List.length_singleton, h4] at hge
    omega
  · exact posG_sound hp hlt rfl rfl rfl h h4

end E985

namespace E985

theorem cb_and {a b : Bool} (h : cb a b false = true) : a = true ∧ b = true := by
  cases a <;> simp_all [cb]

theorem cnd_bit {c : Bool} {x i : Nat} (h : (cnd c x 0).testBit i = true) :
    c = true ∧ x.testBit i = true := by
  cases c <;> simp_all [cnd]

theorem dblF_bit (d f i : Nat) (h : (dblF d f).testBit i = true) : d ∣ i := by
  induction f generalizing i with
  | zero =>
    change (1 : Nat).testBit i = true at h
    rw [Nat.testBit_one_eq_true_iff_self_eq_zero] at h
    subst h
    exact dvd_zero d
  | succ t ih =>
    change (Nat.lor (dblF d t) (Nat.shiftLeft (dblF d t) (Nat.mul d (Nat.pow 2 t)))).testBit i = true at h
    rw [Nat.lor_eq, rshl, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq] at h
    rcases h with h | ⟨hge, h⟩
    · exact ih i h
    · have h1 := ih _ h
      have h2 : d ∣ Nat.mul d (Nat.pow 2 t) := Dvd.intro _ rfl
      have := Nat.dvd_add h1 h2
      rwa [Nat.sub_add_cancel hge] at this

theorem shift_bit (d N st i : Nat) (h : (Nat.shiftLeft (dbl d N) st).testBit i = true) :
    st ≤ i ∧ d ∣ i - st := by
  rw [rshl, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1, dblF_bit d _ _ h.2⟩

theorem cmask_sound (lo N d i : Nat) (h : (cmask lo N d).testBit i = true) : ¬ (lo + 2*i).Prime := by
  unfold cmask at h
  dsimp only at h
  obtain ⟨hc, h⟩ := cnd_bit h
  obtain ⟨hd2, hc⟩ := cb_and hc
  obtain ⟨hmod, hc⟩ := cb_and hc
  rw [Nat.ble_eq] at hd2 hc
  rw [rbeq, rmod] at hmod
  obtain ⟨hst, hdv⟩ := shift_bit d N _ i h
  generalize Nat.div (Nat.sub (Nat.mul d (Nat.add (Nat.max 3 (Nat.div (Nat.sub (Nat.add lo d) 1) d))
    (Nat.sub 1 (Nat.mod (Nat.max 3 (Nat.div (Nat.sub (Nat.add lo d) 1) d)) 2)))) lo) 2 = st at *
  simp only [Nat.add_eq, Nat.mul_eq] at hmod hc
  intro hp
  have hdvd : d ∣ lo + 2*i := by
    have h1 : d ∣ lo + 2*st := Nat.dvd_of_mod_eq_zero hmod
    have h2 : d ∣ 2*(i - st) := Dvd.dvd.mul_left hdv 2
    have := Nat.dvd_add h1 h2
    rwa [show lo + 2*st + 2*(i - st) = lo + 2*i by omega] at this
  rcases (Nat.dvd_prime hp).mp hdvd with h1 | h1
  · omega
  · omega

theorem comp_sound (lo N k j i : Nat) (h : (comp lo N k j).testBit i = true) : ¬ (lo + 2*i).Prime := by
  induction k generalizing j with
  | zero =>
    change (cnd (Nat.ble (Nat.add lo (Nat.mul 2 N)) (Nat.mul (leaf j) (leaf j))) 0
      (cmask lo N (leaf j))).testBit i = true at h
    rw [cnd_eq] at h
    split at h
    · simp at h
    · exact cmask_sound lo N _ i h
  | succ t ih =>
    change (Nat.lor (comp lo N t j) (comp lo N t (Nat.add j (Nat.pow 2 t)))).testBit i = true at h
    rw [Nat.lor_eq, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ih j h
    · exact ih _ h

theorem live_bit (lo N i : Nat) (hi : i < N) (hp : (lo + 2*i).Prime) : (live lo N).testBit i = true := by
  unfold live
  have hc : (comp lo N 11 0).testBit i = false := by
    by_contra h
    exact comp_sound lo N 11 0 i (by simpa using h) hp
  simp only [Nat.xor_eq, Nat.land_eq, Nat.sub_eq, Nat.pow_eq, Nat.testBit_xor, Nat.testBit_and,
    Nat.testBit_two_pow_sub_one, hc]
  simp [hi]

theorem nmask_sound (lo N d i : Nat) (hlo : 1 ≤ lo) (h : (nmask lo N d).testBit i = true) :
    d ∣ lo + 2*i - 1 := by
  unfold nmask at h
  dsimp only at h
  obtain ⟨hmod, h⟩ := cnd_bit h
  rw [rbeq, rmod] at hmod
  obtain ⟨hst, hdv⟩ := shift_bit d N _ i h
  generalize Nat.mod (Nat.mul (Nat.mod (Nat.sub (Nat.add d 1) (Nat.mod lo d)) d) (Nat.div (Nat.add d 1) 2)) d
    = st at *
  simp only [Nat.add_eq, Nat.mul_eq, Nat.sub_eq] at hmod
  have h1 : d ∣ lo + 2*st - 1 := Nat.dvd_of_mod_eq_zero hmod
  have h2 : d ∣ 2*(i - st) := Dvd.dvd.mul_left hdv 2
  have := Nat.dvd_add h1 h2
  rwa [show lo + 2*st - 1 + 2*(i - st) = lo + 2*i - 1 by omega] at this

theorem cnt_sound (lo N i : Nat) (hlo : 1 ≤ lo) (l : List Nat) :
    ((cnt lo N l).1.testBit i = true → 1 ≤ (l.filter (fun d => decide (d ∣ lo + 2*i - 1))).length) ∧
    ((cnt lo N l).2.1.testBit i = true → 2 ≤ (l.filter (fun d => decide (d ∣ lo + 2*i - 1))).length) ∧
    ((cnt lo N l).2.2.1.testBit i = true → 3 ≤ (l.filter (fun d => decide (d ∣ lo + 2*i - 1))).length) ∧
    ((cnt lo N l).2.2.2.testBit i = true → 4 ≤ (l.filter (fun d => decide (d ∣ lo + 2*i - 1))).length) := by
  induction l with
  | nil => simp [cnt]
  | cons d l ih =>
    obtain ⟨i1, i2, i3, i4⟩ := ih
    have hm : (nmask lo N d).testBit i = true →
        (List.filter (fun d => decide (d ∣ lo + 2*i - 1)) (d :: l)).length =
          (List.filter (fun d => decide (d ∣ lo + 2*i - 1)) l).length + 1 := by
      intro h
      rw [List.filter_cons_of_pos (by simpa using nmask_sound lo N d i hlo h), List.length_cons]
    have hle : (List.filter (fun d => decide (d ∣ lo + 2*i - 1)) l).length ≤
        (List.filter (fun d => decide (d ∣ lo + 2*i - 1)) (d :: l)).length := by
      rw [List.filter_cons]
      split <;> simp
    change ((Nat.lor (cnt lo N l).1 (nmask lo N d)).testBit i = true → _) ∧
      ((Nat.lor (cnt lo N l).2.1 (Nat.land (cnt lo N l).1 (nmask lo N d))).testBit i = true → _) ∧
      ((Nat.lor (cnt lo N l).2.2.1 (Nat.land (cnt lo N l).2.1 (nmask lo N d))).testBit i = true → _) ∧
      ((Nat.lor (cnt lo N l).2.2.2 (Nat.land (cnt lo N l).2.2.1 (nmask lo N d))).testBit i = true → _)
    simp only [Nat.lor_eq, Nat.land_eq, Nat.testBit_or, Nat.testBit_and, Bool.or_eq_true, Bool.and_eq_true]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro (h | h)
      · have := i1 h; omega
      · have := hm h; omega
    · rintro (h | ⟨h, h'⟩)
      · have := i2 h; omega
      · have := i1 h; have := hm h'; omega
    · rintro (h | ⟨h, h'⟩)
      · have := i3 h; omega
      · have := i2 h; have := hm h'; omega
    · rintro (h | ⟨h, h'⟩)
      · have := i4 h; omega
      · have := i3 h; have := hm h'; omega

theorem wordIter_sound (f : Nat → Bool) (fuel w i0 : Nat) (h : wordIter f fuel w i0 = true) :
    ∀ j, w.testBit j = true → f (i0 + j) = true := by
  induction fuel generalizing w with
  | zero =>
    change Nat.beq w 0 = true at h
    rw [rbeq] at h
    subst h
    simp
  | succ t ih =>
    change cb (Nat.beq w 0) true (cb (f (Nat.add i0 (dec w)))
      (wordIter f t (Nat.xor w (Nat.shiftLeft 1 (dec w))) i0) false) = true at h
    rw [cb_eq] at h
    split at h
    · next hw =>
      rw [rbeq] at hw
      subst hw
      simp
    · rw [cb_eq] at h
      split at h
      swap
      · exact absurd h (by simp)
      next hf =>
      intro j hj
      by_cases hjd : j = dec w
      · subst hjd
        exact hf
      · apply ih _ h
        rw [Nat.xor_eq, rshl, Nat.testBit_xor, hj, Nat.testBit_shiftLeft]
        have : (1 : Nat).testBit (j - dec w) = true → j - dec w = 0 :=
          Nat.testBit_one_eq_true_iff_self_eq_zero.mp
        by_cases hge : j ≥ dec w
        · have hne : ¬ (j - dec w = 0) := by omega
          have : (1 : Nat).testBit (j - dec w) = false := by
            by_contra hc
            exact hne (this (by simpa using hc))
          simp [this]
        · simp [hge]

theorem walk_sound (f : Nat → Bool) (k mask i0 : Nat) (h : walk f k mask i0 = true) :
    ∀ j, mask.testBit j = true → f (i0 + j) = true := by
  induction k generalizing mask i0 with
  | zero => exact wordIter_sound f 64 mask i0 h
  | succ t ih =>
    change cb (Nat.beq mask 0) true
      (cb (walk f t (Nat.land mask (Nat.sub (Nat.pow 2 (Nat.mul 64 (Nat.pow 2 t))) 1)) i0)
        (walk f t (Nat.shiftRight mask (Nat.mul 64 (Nat.pow 2 t))) (Nat.add i0 (Nat.mul 64 (Nat.pow 2 t))))
        false) = true at h
    rw [cb_eq] at h
    split at h
    · next hw =>
      rw [rbeq] at hw
      subst hw
      simp
    · rw [cb_eq] at h
      split at h
      swap
      · exact absurd h (by simp)
      next hlo =>
      intro j hj
      by_cases hjs : j < 64 * 2^t
      · apply ih _ _ hlo
        rw [Nat.land_eq, Nat.sub_eq, Nat.pow_eq, Nat.testBit_and, hj, Nat.testBit_two_pow_sub_one]
        simpa using hjs
      · have := ih _ _ h (j - 64 * 2^t) (by
          rw [Nat.shiftRight_eq, Nat.testBit_shiftRight]
          rwa [show Nat.mul 64 (Nat.pow 2 t) + (j - 64 * 2^t) = j by
            simp only [Nat.mul_eq, Nat.pow_eq]; omega])
        rwa [show Nat.add i0 (Nat.mul 64 (Nat.pow 2 t)) + (j - 64 * 2^t) = i0 + j by
          simp only [Nat.mul_eq, Nat.pow_eq, Nat.add_eq]; omega] at this

theorem block_sound {lo N k : Nat} (hlo : 1 ≤ lo) (h : blockOK lo N k = true) {i : Nat} (hi : i < N)
    (hp : (lo + 2*i).Prime) (hlt : lo + 2*i < 10^8) (h4 : (lo + 2*i - 1).primeFactors.card = 4) :
    ∃ q : Nat, q.Prime ∧ q ≤ 223 ∧ q < lo + 2*i ∧
      ∀ s ∈ (lo + 2*i - 1).primeFactors, q^((lo + 2*i - 1)/s) % (lo + 2*i) ≠ 1 := by
  obtain ⟨hn0, h2⟩ := pred_even hp h4
  obtain ⟨hpw, hel⟩ := okL_spec 0 lst 2 lst_ok
  obtain ⟨_, _, c3, c4⟩ := cnt_sound lo N i hlo lst
  have hfil : ∀ m, m ≤ (lst.filter (fun d => decide (d ∣ lo + 2*i - 1))).length → m + 1 ≤ 4 := by
    intro m hm
    have := card_ge hn0 h2 (lst.filter (fun d => decide (d ∣ lo + 2*i - 1))) (hpw.filter _)
      (by
        intro a ha
        obtain ⟨ha1, ha2⟩ := List.mem_filter.mp ha
        exact ⟨(hel a ha1).1, (hel a ha1).2.1, of_decide_eq_true ha2⟩)
    rw [h4] at this
    omega
  have hbit : (Nat.land (live lo N) (Nat.xor (Nat.sub (Nat.pow 2 N) 1)
      (Nat.land (Nat.sub (Nat.pow 2 N) 1) (cnt lo N lst).2.2.2))).testBit i = true := by
    have hc4 : (cnt lo N lst).2.2.2.testBit i = false := by
      by_contra hc
      have := hfil 4 (c4 (by simpa using hc))
      omega
    simp only [Nat.xor_eq, Nat.land_eq, Nat.sub_eq, Nat.pow_eq, Nat.testBit_xor, Nat.testBit_and,
      Nat.testBit_two_pow_sub_one, hc4, live_bit lo N i hi hp]
    simp [hi]
  have hw := walk_sound _ k _ 0 h i hbit
  rw [cb_eq] at hw
  split at hw
  · exact absurd hw (by simp)
  next hpos =>
  rw [rbeq, Nat.zero_add] at hpos
  refine pos_sound hp hlt ?_ hpos h4
  intro hb
  apply c3
  rw [rbeq, Nat.land_eq, Nat.shiftRight_eq, Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow] at hb
  rw [Nat.testBit_eq_decide_div_mod_eq]
  simpa using hb

theorem cover32768 {lo0 B : Nat} (hodd : lo0 % 2 = 1)
    (hall : ∀ b, b < B → blockOK (lo0 + 65536*b) 32768 9 = true)
    {p : Nat} (hp : p.Prime) (h0 : lo0 ≤ p) (h1 : p < lo0 + 65536*B) (hlt : p < 10^8)
    (h4 : (p-1).primeFactors.card = 4) :
    ∃ q : Nat, q.Prime ∧ q ≤ 223 ∧ q < p ∧ ∀ s ∈ (p-1).primeFactors, q^((p-1)/s) % p ≠ 1 := by
  obtain ⟨hn0, h2⟩ := pred_even hp h4
  have hb : (p - lo0) / 65536 < B := by omega
  have hi : (p - lo0) % 65536 / 2 < 32768 := by omega
  have he : p = lo0 + 65536 * ((p - lo0) / 65536) + 2 * ((p - lo0) % 65536 / 2) := by omega
  obtain ⟨b, i, hb', hi', rfl⟩ : ∃ b i, b < B ∧ i < 32768 ∧ p = lo0 + 65536*b + 2*i :=
    ⟨_, _, hb, hi, he⟩
  exact block_sound (by omega) (hall b hb') hi' hp hlt h4


set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk0 : PLift (blockOK (62972161 + 65536*0) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk1 : PLift (blockOK (62972161 + 65536*1) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk2 : PLift (blockOK (62972161 + 65536*2) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk3 : PLift (blockOK (62972161 + 65536*3) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk4 : PLift (blockOK (62972161 + 65536*4) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk5 : PLift (blockOK (62972161 + 65536*5) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk6 : PLift (blockOK (62972161 + 65536*6) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk7 : PLift (blockOK (62972161 + 65536*7) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk8 : PLift (blockOK (62972161 + 65536*8) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk9 : PLift (blockOK (62972161 + 65536*9) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk10 : PLift (blockOK (62972161 + 65536*10) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk11 : PLift (blockOK (62972161 + 65536*11) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk12 : PLift (blockOK (62972161 + 65536*12) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk13 : PLift (blockOK (62972161 + 65536*13) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk14 : PLift (blockOK (62972161 + 65536*14) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk15 : PLift (blockOK (62972161 + 65536*15) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk16 : PLift (blockOK (62972161 + 65536*16) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk17 : PLift (blockOK (62972161 + 65536*17) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk18 : PLift (blockOK (62972161 + 65536*18) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk19 : PLift (blockOK (62972161 + 65536*19) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk20 : PLift (blockOK (62972161 + 65536*20) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk21 : PLift (blockOK (62972161 + 65536*21) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk22 : PLift (blockOK (62972161 + 65536*22) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk23 : PLift (blockOK (62972161 + 65536*23) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk24 : PLift (blockOK (62972161 + 65536*24) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk25 : PLift (blockOK (62972161 + 65536*25) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk26 : PLift (blockOK (62972161 + 65536*26) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk27 : PLift (blockOK (62972161 + 65536*27) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk28 : PLift (blockOK (62972161 + 65536*28) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk29 : PLift (blockOK (62972161 + 65536*29) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk30 : PLift (blockOK (62972161 + 65536*30) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk31 : PLift (blockOK (62972161 + 65536*31) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk32 : PLift (blockOK (62972161 + 65536*32) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk33 : PLift (blockOK (62972161 + 65536*33) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk34 : PLift (blockOK (62972161 + 65536*34) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk35 : PLift (blockOK (62972161 + 65536*35) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk36 : PLift (blockOK (62972161 + 65536*36) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk37 : PLift (blockOK (62972161 + 65536*37) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk38 : PLift (blockOK (62972161 + 65536*38) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk39 : PLift (blockOK (62972161 + 65536*39) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk40 : PLift (blockOK (62972161 + 65536*40) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk41 : PLift (blockOK (62972161 + 65536*41) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk42 : PLift (blockOK (62972161 + 65536*42) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk43 : PLift (blockOK (62972161 + 65536*43) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk44 : PLift (blockOK (62972161 + 65536*44) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk45 : PLift (blockOK (62972161 + 65536*45) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk46 : PLift (blockOK (62972161 + 65536*46) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk47 : PLift (blockOK (62972161 + 65536*47) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk48 : PLift (blockOK (62972161 + 65536*48) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk49 : PLift (blockOK (62972161 + 65536*49) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk50 : PLift (blockOK (62972161 + 65536*50) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk51 : PLift (blockOK (62972161 + 65536*51) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk52 : PLift (blockOK (62972161 + 65536*52) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk53 : PLift (blockOK (62972161 + 65536*53) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk54 : PLift (blockOK (62972161 + 65536*54) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk55 : PLift (blockOK (62972161 + 65536*55) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk56 : PLift (blockOK (62972161 + 65536*56) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk57 : PLift (blockOK (62972161 + 65536*57) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk58 : PLift (blockOK (62972161 + 65536*58) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk59 : PLift (blockOK (62972161 + 65536*59) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk60 : PLift (blockOK (62972161 + 65536*60) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk61 : PLift (blockOK (62972161 + 65536*61) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk62 : PLift (blockOK (62972161 + 65536*62) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk63 : PLift (blockOK (62972161 + 65536*63) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk64 : PLift (blockOK (62972161 + 65536*64) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk65 : PLift (blockOK (62972161 + 65536*65) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk66 : PLift (blockOK (62972161 + 65536*66) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk67 : PLift (blockOK (62972161 + 65536*67) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk68 : PLift (blockOK (62972161 + 65536*68) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk69 : PLift (blockOK (62972161 + 65536*69) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk70 : PLift (blockOK (62972161 + 65536*70) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk71 : PLift (blockOK (62972161 + 65536*71) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk72 : PLift (blockOK (62972161 + 65536*72) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk73 : PLift (blockOK (62972161 + 65536*73) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk74 : PLift (blockOK (62972161 + 65536*74) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk75 : PLift (blockOK (62972161 + 65536*75) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk76 : PLift (blockOK (62972161 + 65536*76) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk77 : PLift (blockOK (62972161 + 65536*77) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk78 : PLift (blockOK (62972161 + 65536*78) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk79 : PLift (blockOK (62972161 + 65536*79) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk80 : PLift (blockOK (62972161 + 65536*80) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk81 : PLift (blockOK (62972161 + 65536*81) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk82 : PLift (blockOK (62972161 + 65536*82) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk83 : PLift (blockOK (62972161 + 65536*83) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk84 : PLift (blockOK (62972161 + 65536*84) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk85 : PLift (blockOK (62972161 + 65536*85) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk86 : PLift (blockOK (62972161 + 65536*86) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk87 : PLift (blockOK (62972161 + 65536*87) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk88 : PLift (blockOK (62972161 + 65536*88) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk89 : PLift (blockOK (62972161 + 65536*89) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk90 : PLift (blockOK (62972161 + 65536*90) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk91 : PLift (blockOK (62972161 + 65536*91) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk92 : PLift (blockOK (62972161 + 65536*92) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk93 : PLift (blockOK (62972161 + 65536*93) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk94 : PLift (blockOK (62972161 + 65536*94) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk95 : PLift (blockOK (62972161 + 65536*95) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk96 : PLift (blockOK (62972161 + 65536*96) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk97 : PLift (blockOK (62972161 + 65536*97) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk98 : PLift (blockOK (62972161 + 65536*98) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk99 : PLift (blockOK (62972161 + 65536*99) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk100 : PLift (blockOK (62972161 + 65536*100) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk101 : PLift (blockOK (62972161 + 65536*101) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk102 : PLift (blockOK (62972161 + 65536*102) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk103 : PLift (blockOK (62972161 + 65536*103) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk104 : PLift (blockOK (62972161 + 65536*104) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk105 : PLift (blockOK (62972161 + 65536*105) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk106 : PLift (blockOK (62972161 + 65536*106) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk107 : PLift (blockOK (62972161 + 65536*107) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk108 : PLift (blockOK (62972161 + 65536*108) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk109 : PLift (blockOK (62972161 + 65536*109) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk110 : PLift (blockOK (62972161 + 65536*110) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk111 : PLift (blockOK (62972161 + 65536*111) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk112 : PLift (blockOK (62972161 + 65536*112) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk113 : PLift (blockOK (62972161 + 65536*113) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk114 : PLift (blockOK (62972161 + 65536*114) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk115 : PLift (blockOK (62972161 + 65536*115) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk116 : PLift (blockOK (62972161 + 65536*116) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk117 : PLift (blockOK (62972161 + 65536*117) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk118 : PLift (blockOK (62972161 + 65536*118) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk119 : PLift (blockOK (62972161 + 65536*119) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk120 : PLift (blockOK (62972161 + 65536*120) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk121 : PLift (blockOK (62972161 + 65536*121) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk122 : PLift (blockOK (62972161 + 65536*122) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk123 : PLift (blockOK (62972161 + 65536*123) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk124 : PLift (blockOK (62972161 + 65536*124) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk125 : PLift (blockOK (62972161 + 65536*125) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk126 : PLift (blockOK (62972161 + 65536*126) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk127 : PLift (blockOK (62972161 + 65536*127) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk128 : PLift (blockOK (62972161 + 65536*128) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk129 : PLift (blockOK (62972161 + 65536*129) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk130 : PLift (blockOK (62972161 + 65536*130) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk131 : PLift (blockOK (62972161 + 65536*131) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk132 : PLift (blockOK (62972161 + 65536*132) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk133 : PLift (blockOK (62972161 + 65536*133) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk134 : PLift (blockOK (62972161 + 65536*134) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk135 : PLift (blockOK (62972161 + 65536*135) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk136 : PLift (blockOK (62972161 + 65536*136) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk137 : PLift (blockOK (62972161 + 65536*137) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk138 : PLift (blockOK (62972161 + 65536*138) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk139 : PLift (blockOK (62972161 + 65536*139) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk140 : PLift (blockOK (62972161 + 65536*140) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk141 : PLift (blockOK (62972161 + 65536*141) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk142 : PLift (blockOK (62972161 + 65536*142) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk143 : PLift (blockOK (62972161 + 65536*143) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk144 : PLift (blockOK (62972161 + 65536*144) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk145 : PLift (blockOK (62972161 + 65536*145) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk146 : PLift (blockOK (62972161 + 65536*146) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk147 : PLift (blockOK (62972161 + 65536*147) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk148 : PLift (blockOK (62972161 + 65536*148) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk149 : PLift (blockOK (62972161 + 65536*149) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk150 : PLift (blockOK (62972161 + 65536*150) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk151 : PLift (blockOK (62972161 + 65536*151) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk152 : PLift (blockOK (62972161 + 65536*152) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk153 : PLift (blockOK (62972161 + 65536*153) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk154 : PLift (blockOK (62972161 + 65536*154) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk155 : PLift (blockOK (62972161 + 65536*155) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk156 : PLift (blockOK (62972161 + 65536*156) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk157 : PLift (blockOK (62972161 + 65536*157) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk158 : PLift (blockOK (62972161 + 65536*158) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk159 : PLift (blockOK (62972161 + 65536*159) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk160 : PLift (blockOK (62972161 + 65536*160) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk161 : PLift (blockOK (62972161 + 65536*161) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk162 : PLift (blockOK (62972161 + 65536*162) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk163 : PLift (blockOK (62972161 + 65536*163) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk164 : PLift (blockOK (62972161 + 65536*164) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk165 : PLift (blockOK (62972161 + 65536*165) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk166 : PLift (blockOK (62972161 + 65536*166) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk167 : PLift (blockOK (62972161 + 65536*167) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk168 : PLift (blockOK (62972161 + 65536*168) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk169 : PLift (blockOK (62972161 + 65536*169) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk170 : PLift (blockOK (62972161 + 65536*170) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk171 : PLift (blockOK (62972161 + 65536*171) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk172 : PLift (blockOK (62972161 + 65536*172) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk173 : PLift (blockOK (62972161 + 65536*173) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk174 : PLift (blockOK (62972161 + 65536*174) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk175 : PLift (blockOK (62972161 + 65536*175) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk176 : PLift (blockOK (62972161 + 65536*176) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk177 : PLift (blockOK (62972161 + 65536*177) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk178 : PLift (blockOK (62972161 + 65536*178) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk179 : PLift (blockOK (62972161 + 65536*179) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk180 : PLift (blockOK (62972161 + 65536*180) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk181 : PLift (blockOK (62972161 + 65536*181) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk182 : PLift (blockOK (62972161 + 65536*182) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk183 : PLift (blockOK (62972161 + 65536*183) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk184 : PLift (blockOK (62972161 + 65536*184) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk185 : PLift (blockOK (62972161 + 65536*185) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk186 : PLift (blockOK (62972161 + 65536*186) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk187 : PLift (blockOK (62972161 + 65536*187) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk188 : PLift (blockOK (62972161 + 65536*188) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk189 : PLift (blockOK (62972161 + 65536*189) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk190 : PLift (blockOK (62972161 + 65536*190) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk191 : PLift (blockOK (62972161 + 65536*191) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk192 : PLift (blockOK (62972161 + 65536*192) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk193 : PLift (blockOK (62972161 + 65536*193) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk194 : PLift (blockOK (62972161 + 65536*194) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk195 : PLift (blockOK (62972161 + 65536*195) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk196 : PLift (blockOK (62972161 + 65536*196) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk197 : PLift (blockOK (62972161 + 65536*197) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk198 : PLift (blockOK (62972161 + 65536*198) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk199 : PLift (blockOK (62972161 + 65536*199) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk200 : PLift (blockOK (62972161 + 65536*200) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk201 : PLift (blockOK (62972161 + 65536*201) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk202 : PLift (blockOK (62972161 + 65536*202) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk203 : PLift (blockOK (62972161 + 65536*203) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk204 : PLift (blockOK (62972161 + 65536*204) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk205 : PLift (blockOK (62972161 + 65536*205) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk206 : PLift (blockOK (62972161 + 65536*206) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk207 : PLift (blockOK (62972161 + 65536*207) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk208 : PLift (blockOK (62972161 + 65536*208) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk209 : PLift (blockOK (62972161 + 65536*209) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk210 : PLift (blockOK (62972161 + 65536*210) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk211 : PLift (blockOK (62972161 + 65536*211) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk212 : PLift (blockOK (62972161 + 65536*212) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk213 : PLift (blockOK (62972161 + 65536*213) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk214 : PLift (blockOK (62972161 + 65536*214) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk215 : PLift (blockOK (62972161 + 65536*215) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk216 : PLift (blockOK (62972161 + 65536*216) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk217 : PLift (blockOK (62972161 + 65536*217) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk218 : PLift (blockOK (62972161 + 65536*218) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk219 : PLift (blockOK (62972161 + 65536*219) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk220 : PLift (blockOK (62972161 + 65536*220) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk221 : PLift (blockOK (62972161 + 65536*221) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk222 : PLift (blockOK (62972161 + 65536*222) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk223 : PLift (blockOK (62972161 + 65536*223) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk224 : PLift (blockOK (62972161 + 65536*224) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk225 : PLift (blockOK (62972161 + 65536*225) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk226 : PLift (blockOK (62972161 + 65536*226) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk227 : PLift (blockOK (62972161 + 65536*227) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk228 : PLift (blockOK (62972161 + 65536*228) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk229 : PLift (blockOK (62972161 + 65536*229) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk230 : PLift (blockOK (62972161 + 65536*230) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk231 : PLift (blockOK (62972161 + 65536*231) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk232 : PLift (blockOK (62972161 + 65536*232) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk233 : PLift (blockOK (62972161 + 65536*233) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk234 : PLift (blockOK (62972161 + 65536*234) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk235 : PLift (blockOK (62972161 + 65536*235) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk236 : PLift (blockOK (62972161 + 65536*236) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk237 : PLift (blockOK (62972161 + 65536*237) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk238 : PLift (blockOK (62972161 + 65536*238) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk239 : PLift (blockOK (62972161 + 65536*239) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk240 : PLift (blockOK (62972161 + 65536*240) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk241 : PLift (blockOK (62972161 + 65536*241) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk242 : PLift (blockOK (62972161 + 65536*242) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk243 : PLift (blockOK (62972161 + 65536*243) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk244 : PLift (blockOK (62972161 + 65536*244) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk245 : PLift (blockOK (62972161 + 65536*245) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk246 : PLift (blockOK (62972161 + 65536*246) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk247 : PLift (blockOK (62972161 + 65536*247) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk248 : PLift (blockOK (62972161 + 65536*248) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk249 : PLift (blockOK (62972161 + 65536*249) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk250 : PLift (blockOK (62972161 + 65536*250) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk251 : PLift (blockOK (62972161 + 65536*251) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk252 : PLift (blockOK (62972161 + 65536*252) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk253 : PLift (blockOK (62972161 + 65536*253) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk254 : PLift (blockOK (62972161 + 65536*254) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk255 : PLift (blockOK (62972161 + 65536*255) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk256 : PLift (blockOK (62972161 + 65536*256) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk257 : PLift (blockOK (62972161 + 65536*257) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk258 : PLift (blockOK (62972161 + 65536*258) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk259 : PLift (blockOK (62972161 + 65536*259) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk260 : PLift (blockOK (62972161 + 65536*260) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk261 : PLift (blockOK (62972161 + 65536*261) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk262 : PLift (blockOK (62972161 + 65536*262) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk263 : PLift (blockOK (62972161 + 65536*263) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk264 : PLift (blockOK (62972161 + 65536*264) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk265 : PLift (blockOK (62972161 + 65536*265) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk266 : PLift (blockOK (62972161 + 65536*266) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk267 : PLift (blockOK (62972161 + 65536*267) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk268 : PLift (blockOK (62972161 + 65536*268) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk269 : PLift (blockOK (62972161 + 65536*269) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk270 : PLift (blockOK (62972161 + 65536*270) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk271 : PLift (blockOK (62972161 + 65536*271) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk272 : PLift (blockOK (62972161 + 65536*272) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk273 : PLift (blockOK (62972161 + 65536*273) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk274 : PLift (blockOK (62972161 + 65536*274) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk275 : PLift (blockOK (62972161 + 65536*275) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk276 : PLift (blockOK (62972161 + 65536*276) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk277 : PLift (blockOK (62972161 + 65536*277) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk278 : PLift (blockOK (62972161 + 65536*278) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk279 : PLift (blockOK (62972161 + 65536*279) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk280 : PLift (blockOK (62972161 + 65536*280) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk281 : PLift (blockOK (62972161 + 65536*281) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk282 : PLift (blockOK (62972161 + 65536*282) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk283 : PLift (blockOK (62972161 + 65536*283) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk284 : PLift (blockOK (62972161 + 65536*284) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk285 : PLift (blockOK (62972161 + 65536*285) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk286 : PLift (blockOK (62972161 + 65536*286) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk287 : PLift (blockOK (62972161 + 65536*287) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk288 : PLift (blockOK (62972161 + 65536*288) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk289 : PLift (blockOK (62972161 + 65536*289) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk290 : PLift (blockOK (62972161 + 65536*290) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk291 : PLift (blockOK (62972161 + 65536*291) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk292 : PLift (blockOK (62972161 + 65536*292) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk293 : PLift (blockOK (62972161 + 65536*293) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk294 : PLift (blockOK (62972161 + 65536*294) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk295 : PLift (blockOK (62972161 + 65536*295) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk296 : PLift (blockOK (62972161 + 65536*296) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk297 : PLift (blockOK (62972161 + 65536*297) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk298 : PLift (blockOK (62972161 + 65536*298) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk299 : PLift (blockOK (62972161 + 65536*299) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk300 : PLift (blockOK (62972161 + 65536*300) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk301 : PLift (blockOK (62972161 + 65536*301) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk302 : PLift (blockOK (62972161 + 65536*302) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk303 : PLift (blockOK (62972161 + 65536*303) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk304 : PLift (blockOK (62972161 + 65536*304) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk305 : PLift (blockOK (62972161 + 65536*305) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk306 : PLift (blockOK (62972161 + 65536*306) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk307 : PLift (blockOK (62972161 + 65536*307) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk308 : PLift (blockOK (62972161 + 65536*308) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk309 : PLift (blockOK (62972161 + 65536*309) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk310 : PLift (blockOK (62972161 + 65536*310) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk311 : PLift (blockOK (62972161 + 65536*311) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk312 : PLift (blockOK (62972161 + 65536*312) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk313 : PLift (blockOK (62972161 + 65536*313) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk314 : PLift (blockOK (62972161 + 65536*314) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk315 : PLift (blockOK (62972161 + 65536*315) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk316 : PLift (blockOK (62972161 + 65536*316) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk317 : PLift (blockOK (62972161 + 65536*317) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk318 : PLift (blockOK (62972161 + 65536*318) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk319 : PLift (blockOK (62972161 + 65536*319) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk320 : PLift (blockOK (62972161 + 65536*320) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk321 : PLift (blockOK (62972161 + 65536*321) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk322 : PLift (blockOK (62972161 + 65536*322) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk323 : PLift (blockOK (62972161 + 65536*323) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk324 : PLift (blockOK (62972161 + 65536*324) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk325 : PLift (blockOK (62972161 + 65536*325) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk326 : PLift (blockOK (62972161 + 65536*326) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk327 : PLift (blockOK (62972161 + 65536*327) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk328 : PLift (blockOK (62972161 + 65536*328) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk329 : PLift (blockOK (62972161 + 65536*329) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk330 : PLift (blockOK (62972161 + 65536*330) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk331 : PLift (blockOK (62972161 + 65536*331) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk332 : PLift (blockOK (62972161 + 65536*332) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk333 : PLift (blockOK (62972161 + 65536*333) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk334 : PLift (blockOK (62972161 + 65536*334) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk335 : PLift (blockOK (62972161 + 65536*335) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk336 : PLift (blockOK (62972161 + 65536*336) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk337 : PLift (blockOK (62972161 + 65536*337) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk338 : PLift (blockOK (62972161 + 65536*338) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk339 : PLift (blockOK (62972161 + 65536*339) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk340 : PLift (blockOK (62972161 + 65536*340) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk341 : PLift (blockOK (62972161 + 65536*341) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk342 : PLift (blockOK (62972161 + 65536*342) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk343 : PLift (blockOK (62972161 + 65536*343) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk344 : PLift (blockOK (62972161 + 65536*344) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk345 : PLift (blockOK (62972161 + 65536*345) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk346 : PLift (blockOK (62972161 + 65536*346) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk347 : PLift (blockOK (62972161 + 65536*347) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk348 : PLift (blockOK (62972161 + 65536*348) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk349 : PLift (blockOK (62972161 + 65536*349) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk350 : PLift (blockOK (62972161 + 65536*350) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk351 : PLift (blockOK (62972161 + 65536*351) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk352 : PLift (blockOK (62972161 + 65536*352) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk353 : PLift (blockOK (62972161 + 65536*353) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk354 : PLift (blockOK (62972161 + 65536*354) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk355 : PLift (blockOK (62972161 + 65536*355) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk356 : PLift (blockOK (62972161 + 65536*356) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk357 : PLift (blockOK (62972161 + 65536*357) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk358 : PLift (blockOK (62972161 + 65536*358) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk359 : PLift (blockOK (62972161 + 65536*359) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk360 : PLift (blockOK (62972161 + 65536*360) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk361 : PLift (blockOK (62972161 + 65536*361) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk362 : PLift (blockOK (62972161 + 65536*362) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk363 : PLift (blockOK (62972161 + 65536*363) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk364 : PLift (blockOK (62972161 + 65536*364) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk365 : PLift (blockOK (62972161 + 65536*365) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk366 : PLift (blockOK (62972161 + 65536*366) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk367 : PLift (blockOK (62972161 + 65536*367) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk368 : PLift (blockOK (62972161 + 65536*368) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk369 : PLift (blockOK (62972161 + 65536*369) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk370 : PLift (blockOK (62972161 + 65536*370) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk371 : PLift (blockOK (62972161 + 65536*371) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk372 : PLift (blockOK (62972161 + 65536*372) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk373 : PLift (blockOK (62972161 + 65536*373) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk374 : PLift (blockOK (62972161 + 65536*374) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk375 : PLift (blockOK (62972161 + 65536*375) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk376 : PLift (blockOK (62972161 + 65536*376) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk377 : PLift (blockOK (62972161 + 65536*377) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk378 : PLift (blockOK (62972161 + 65536*378) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk379 : PLift (blockOK (62972161 + 65536*379) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk380 : PLift (blockOK (62972161 + 65536*380) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk381 : PLift (blockOK (62972161 + 65536*381) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk382 : PLift (blockOK (62972161 + 65536*382) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk383 : PLift (blockOK (62972161 + 65536*383) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk384 : PLift (blockOK (62972161 + 65536*384) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk385 : PLift (blockOK (62972161 + 65536*385) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk386 : PLift (blockOK (62972161 + 65536*386) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk387 : PLift (blockOK (62972161 + 65536*387) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk388 : PLift (blockOK (62972161 + 65536*388) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk389 : PLift (blockOK (62972161 + 65536*389) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk390 : PLift (blockOK (62972161 + 65536*390) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk391 : PLift (blockOK (62972161 + 65536*391) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk392 : PLift (blockOK (62972161 + 65536*392) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk393 : PLift (blockOK (62972161 + 65536*393) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk394 : PLift (blockOK (62972161 + 65536*394) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk395 : PLift (blockOK (62972161 + 65536*395) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk396 : PLift (blockOK (62972161 + 65536*396) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk397 : PLift (blockOK (62972161 + 65536*397) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk398 : PLift (blockOK (62972161 + 65536*398) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk399 : PLift (blockOK (62972161 + 65536*399) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk400 : PLift (blockOK (62972161 + 65536*400) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk401 : PLift (blockOK (62972161 + 65536*401) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk402 : PLift (blockOK (62972161 + 65536*402) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk403 : PLift (blockOK (62972161 + 65536*403) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk404 : PLift (blockOK (62972161 + 65536*404) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk405 : PLift (blockOK (62972161 + 65536*405) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk406 : PLift (blockOK (62972161 + 65536*406) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk407 : PLift (blockOK (62972161 + 65536*407) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk408 : PLift (blockOK (62972161 + 65536*408) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk409 : PLift (blockOK (62972161 + 65536*409) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk410 : PLift (blockOK (62972161 + 65536*410) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk411 : PLift (blockOK (62972161 + 65536*411) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk412 : PLift (blockOK (62972161 + 65536*412) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk413 : PLift (blockOK (62972161 + 65536*413) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk414 : PLift (blockOK (62972161 + 65536*414) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk415 : PLift (blockOK (62972161 + 65536*415) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk416 : PLift (blockOK (62972161 + 65536*416) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk417 : PLift (blockOK (62972161 + 65536*417) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk418 : PLift (blockOK (62972161 + 65536*418) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk419 : PLift (blockOK (62972161 + 65536*419) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk420 : PLift (blockOK (62972161 + 65536*420) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk421 : PLift (blockOK (62972161 + 65536*421) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk422 : PLift (blockOK (62972161 + 65536*422) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk423 : PLift (blockOK (62972161 + 65536*423) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk424 : PLift (blockOK (62972161 + 65536*424) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk425 : PLift (blockOK (62972161 + 65536*425) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk426 : PLift (blockOK (62972161 + 65536*426) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk427 : PLift (blockOK (62972161 + 65536*427) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk428 : PLift (blockOK (62972161 + 65536*428) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk429 : PLift (blockOK (62972161 + 65536*429) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk430 : PLift (blockOK (62972161 + 65536*430) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk431 : PLift (blockOK (62972161 + 65536*431) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk432 : PLift (blockOK (62972161 + 65536*432) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk433 : PLift (blockOK (62972161 + 65536*433) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk434 : PLift (blockOK (62972161 + 65536*434) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk435 : PLift (blockOK (62972161 + 65536*435) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk436 : PLift (blockOK (62972161 + 65536*436) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk437 : PLift (blockOK (62972161 + 65536*437) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk438 : PLift (blockOK (62972161 + 65536*438) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk439 : PLift (blockOK (62972161 + 65536*439) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk440 : PLift (blockOK (62972161 + 65536*440) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk441 : PLift (blockOK (62972161 + 65536*441) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk442 : PLift (blockOK (62972161 + 65536*442) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk443 : PLift (blockOK (62972161 + 65536*443) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk444 : PLift (blockOK (62972161 + 65536*444) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk445 : PLift (blockOK (62972161 + 65536*445) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk446 : PLift (blockOK (62972161 + 65536*446) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk447 : PLift (blockOK (62972161 + 65536*447) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk448 : PLift (blockOK (62972161 + 65536*448) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk449 : PLift (blockOK (62972161 + 65536*449) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk450 : PLift (blockOK (62972161 + 65536*450) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk451 : PLift (blockOK (62972161 + 65536*451) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk452 : PLift (blockOK (62972161 + 65536*452) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk453 : PLift (blockOK (62972161 + 65536*453) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk454 : PLift (blockOK (62972161 + 65536*454) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk455 : PLift (blockOK (62972161 + 65536*455) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk456 : PLift (blockOK (62972161 + 65536*456) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk457 : PLift (blockOK (62972161 + 65536*457) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk458 : PLift (blockOK (62972161 + 65536*458) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk459 : PLift (blockOK (62972161 + 65536*459) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk460 : PLift (blockOK (62972161 + 65536*460) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk461 : PLift (blockOK (62972161 + 65536*461) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk462 : PLift (blockOK (62972161 + 65536*462) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk463 : PLift (blockOK (62972161 + 65536*463) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk464 : PLift (blockOK (62972161 + 65536*464) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk465 : PLift (blockOK (62972161 + 65536*465) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk466 : PLift (blockOK (62972161 + 65536*466) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk467 : PLift (blockOK (62972161 + 65536*467) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk468 : PLift (blockOK (62972161 + 65536*468) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk469 : PLift (blockOK (62972161 + 65536*469) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk470 : PLift (blockOK (62972161 + 65536*470) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk471 : PLift (blockOK (62972161 + 65536*471) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk472 : PLift (blockOK (62972161 + 65536*472) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk473 : PLift (blockOK (62972161 + 65536*473) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk474 : PLift (blockOK (62972161 + 65536*474) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk475 : PLift (blockOK (62972161 + 65536*475) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk476 : PLift (blockOK (62972161 + 65536*476) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk477 : PLift (blockOK (62972161 + 65536*477) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk478 : PLift (blockOK (62972161 + 65536*478) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk479 : PLift (blockOK (62972161 + 65536*479) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk480 : PLift (blockOK (62972161 + 65536*480) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk481 : PLift (blockOK (62972161 + 65536*481) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk482 : PLift (blockOK (62972161 + 65536*482) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk483 : PLift (blockOK (62972161 + 65536*483) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk484 : PLift (blockOK (62972161 + 65536*484) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk485 : PLift (blockOK (62972161 + 65536*485) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk486 : PLift (blockOK (62972161 + 65536*486) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk487 : PLift (blockOK (62972161 + 65536*487) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk488 : PLift (blockOK (62972161 + 65536*488) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk489 : PLift (blockOK (62972161 + 65536*489) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk490 : PLift (blockOK (62972161 + 65536*490) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk491 : PLift (blockOK (62972161 + 65536*491) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk492 : PLift (blockOK (62972161 + 65536*492) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk493 : PLift (blockOK (62972161 + 65536*493) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk494 : PLift (blockOK (62972161 + 65536*494) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk495 : PLift (blockOK (62972161 + 65536*495) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk496 : PLift (blockOK (62972161 + 65536*496) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk497 : PLift (blockOK (62972161 + 65536*497) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk498 : PLift (blockOK (62972161 + 65536*498) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk499 : PLift (blockOK (62972161 + 65536*499) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk500 : PLift (blockOK (62972161 + 65536*500) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk501 : PLift (blockOK (62972161 + 65536*501) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk502 : PLift (blockOK (62972161 + 65536*502) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk503 : PLift (blockOK (62972161 + 65536*503) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk504 : PLift (blockOK (62972161 + 65536*504) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk505 : PLift (blockOK (62972161 + 65536*505) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk506 : PLift (blockOK (62972161 + 65536*506) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk507 : PLift (blockOK (62972161 + 65536*507) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk508 : PLift (blockOK (62972161 + 65536*508) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk509 : PLift (blockOK (62972161 + 65536*509) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk510 : PLift (blockOK (62972161 + 65536*510) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk511 : PLift (blockOK (62972161 + 65536*511) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk512 : PLift (blockOK (62972161 + 65536*512) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk513 : PLift (blockOK (62972161 + 65536*513) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk514 : PLift (blockOK (62972161 + 65536*514) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk515 : PLift (blockOK (62972161 + 65536*515) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk516 : PLift (blockOK (62972161 + 65536*516) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk517 : PLift (blockOK (62972161 + 65536*517) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk518 : PLift (blockOK (62972161 + 65536*518) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk519 : PLift (blockOK (62972161 + 65536*519) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk520 : PLift (blockOK (62972161 + 65536*520) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk521 : PLift (blockOK (62972161 + 65536*521) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk522 : PLift (blockOK (62972161 + 65536*522) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk523 : PLift (blockOK (62972161 + 65536*523) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk524 : PLift (blockOK (62972161 + 65536*524) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk525 : PLift (blockOK (62972161 + 65536*525) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk526 : PLift (blockOK (62972161 + 65536*526) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk527 : PLift (blockOK (62972161 + 65536*527) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk528 : PLift (blockOK (62972161 + 65536*528) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk529 : PLift (blockOK (62972161 + 65536*529) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk530 : PLift (blockOK (62972161 + 65536*530) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk531 : PLift (blockOK (62972161 + 65536*531) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk532 : PLift (blockOK (62972161 + 65536*532) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk533 : PLift (blockOK (62972161 + 65536*533) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk534 : PLift (blockOK (62972161 + 65536*534) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk535 : PLift (blockOK (62972161 + 65536*535) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk536 : PLift (blockOK (62972161 + 65536*536) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk537 : PLift (blockOK (62972161 + 65536*537) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk538 : PLift (blockOK (62972161 + 65536*538) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk539 : PLift (blockOK (62972161 + 65536*539) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk540 : PLift (blockOK (62972161 + 65536*540) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk541 : PLift (blockOK (62972161 + 65536*541) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk542 : PLift (blockOK (62972161 + 65536*542) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk543 : PLift (blockOK (62972161 + 65536*543) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk544 : PLift (blockOK (62972161 + 65536*544) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk545 : PLift (blockOK (62972161 + 65536*545) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk546 : PLift (blockOK (62972161 + 65536*546) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk547 : PLift (blockOK (62972161 + 65536*547) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk548 : PLift (blockOK (62972161 + 65536*548) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk549 : PLift (blockOK (62972161 + 65536*549) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk550 : PLift (blockOK (62972161 + 65536*550) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk551 : PLift (blockOK (62972161 + 65536*551) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk552 : PLift (blockOK (62972161 + 65536*552) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk553 : PLift (blockOK (62972161 + 65536*553) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk554 : PLift (blockOK (62972161 + 65536*554) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk555 : PLift (blockOK (62972161 + 65536*555) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk556 : PLift (blockOK (62972161 + 65536*556) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk557 : PLift (blockOK (62972161 + 65536*557) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk558 : PLift (blockOK (62972161 + 65536*558) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk559 : PLift (blockOK (62972161 + 65536*559) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk560 : PLift (blockOK (62972161 + 65536*560) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk561 : PLift (blockOK (62972161 + 65536*561) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk562 : PLift (blockOK (62972161 + 65536*562) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk563 : PLift (blockOK (62972161 + 65536*563) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def blk564 : PLift (blockOK (62972161 + 65536*564) 32768 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem all_blk : ∀ b, b < 565 → blockOK (62972161 + 65536*b) 32768 9 = true := by
  intro b hb
  interval_cases b
  · exact blk0.down
  · exact blk1.down
  · exact blk2.down
  · exact blk3.down
  · exact blk4.down
  · exact blk5.down
  · exact blk6.down
  · exact blk7.down
  · exact blk8.down
  · exact blk9.down
  · exact blk10.down
  · exact blk11.down
  · exact blk12.down
  · exact blk13.down
  · exact blk14.down
  · exact blk15.down
  · exact blk16.down
  · exact blk17.down
  · exact blk18.down
  · exact blk19.down
  · exact blk20.down
  · exact blk21.down
  · exact blk22.down
  · exact blk23.down
  · exact blk24.down
  · exact blk25.down
  · exact blk26.down
  · exact blk27.down
  · exact blk28.down
  · exact blk29.down
  · exact blk30.down
  · exact blk31.down
  · exact blk32.down
  · exact blk33.down
  · exact blk34.down
  · exact blk35.down
  · exact blk36.down
  · exact blk37.down
  · exact blk38.down
  · exact blk39.down
  · exact blk40.down
  · exact blk41.down
  · exact blk42.down
  · exact blk43.down
  · exact blk44.down
  · exact blk45.down
  · exact blk46.down
  · exact blk47.down
  · exact blk48.down
  · exact blk49.down
  · exact blk50.down
  · exact blk51.down
  · exact blk52.down
  · exact blk53.down
  · exact blk54.down
  · exact blk55.down
  · exact blk56.down
  · exact blk57.down
  · exact blk58.down
  · exact blk59.down
  · exact blk60.down
  · exact blk61.down
  · exact blk62.down
  · exact blk63.down
  · exact blk64.down
  · exact blk65.down
  · exact blk66.down
  · exact blk67.down
  · exact blk68.down
  · exact blk69.down
  · exact blk70.down
  · exact blk71.down
  · exact blk72.down
  · exact blk73.down
  · exact blk74.down
  · exact blk75.down
  · exact blk76.down
  · exact blk77.down
  · exact blk78.down
  · exact blk79.down
  · exact blk80.down
  · exact blk81.down
  · exact blk82.down
  · exact blk83.down
  · exact blk84.down
  · exact blk85.down
  · exact blk86.down
  · exact blk87.down
  · exact blk88.down
  · exact blk89.down
  · exact blk90.down
  · exact blk91.down
  · exact blk92.down
  · exact blk93.down
  · exact blk94.down
  · exact blk95.down
  · exact blk96.down
  · exact blk97.down
  · exact blk98.down
  · exact blk99.down
  · exact blk100.down
  · exact blk101.down
  · exact blk102.down
  · exact blk103.down
  · exact blk104.down
  · exact blk105.down
  · exact blk106.down
  · exact blk107.down
  · exact blk108.down
  · exact blk109.down
  · exact blk110.down
  · exact blk111.down
  · exact blk112.down
  · exact blk113.down
  · exact blk114.down
  · exact blk115.down
  · exact blk116.down
  · exact blk117.down
  · exact blk118.down
  · exact blk119.down
  · exact blk120.down
  · exact blk121.down
  · exact blk122.down
  · exact blk123.down
  · exact blk124.down
  · exact blk125.down
  · exact blk126.down
  · exact blk127.down
  · exact blk128.down
  · exact blk129.down
  · exact blk130.down
  · exact blk131.down
  · exact blk132.down
  · exact blk133.down
  · exact blk134.down
  · exact blk135.down
  · exact blk136.down
  · exact blk137.down
  · exact blk138.down
  · exact blk139.down
  · exact blk140.down
  · exact blk141.down
  · exact blk142.down
  · exact blk143.down
  · exact blk144.down
  · exact blk145.down
  · exact blk146.down
  · exact blk147.down
  · exact blk148.down
  · exact blk149.down
  · exact blk150.down
  · exact blk151.down
  · exact blk152.down
  · exact blk153.down
  · exact blk154.down
  · exact blk155.down
  · exact blk156.down
  · exact blk157.down
  · exact blk158.down
  · exact blk159.down
  · exact blk160.down
  · exact blk161.down
  · exact blk162.down
  · exact blk163.down
  · exact blk164.down
  · exact blk165.down
  · exact blk166.down
  · exact blk167.down
  · exact blk168.down
  · exact blk169.down
  · exact blk170.down
  · exact blk171.down
  · exact blk172.down
  · exact blk173.down
  · exact blk174.down
  · exact blk175.down
  · exact blk176.down
  · exact blk177.down
  · exact blk178.down
  · exact blk179.down
  · exact blk180.down
  · exact blk181.down
  · exact blk182.down
  · exact blk183.down
  · exact blk184.down
  · exact blk185.down
  · exact blk186.down
  · exact blk187.down
  · exact blk188.down
  · exact blk189.down
  · exact blk190.down
  · exact blk191.down
  · exact blk192.down
  · exact blk193.down
  · exact blk194.down
  · exact blk195.down
  · exact blk196.down
  · exact blk197.down
  · exact blk198.down
  · exact blk199.down
  · exact blk200.down
  · exact blk201.down
  · exact blk202.down
  · exact blk203.down
  · exact blk204.down
  · exact blk205.down
  · exact blk206.down
  · exact blk207.down
  · exact blk208.down
  · exact blk209.down
  · exact blk210.down
  · exact blk211.down
  · exact blk212.down
  · exact blk213.down
  · exact blk214.down
  · exact blk215.down
  · exact blk216.down
  · exact blk217.down
  · exact blk218.down
  · exact blk219.down
  · exact blk220.down
  · exact blk221.down
  · exact blk222.down
  · exact blk223.down
  · exact blk224.down
  · exact blk225.down
  · exact blk226.down
  · exact blk227.down
  · exact blk228.down
  · exact blk229.down
  · exact blk230.down
  · exact blk231.down
  · exact blk232.down
  · exact blk233.down
  · exact blk234.down
  · exact blk235.down
  · exact blk236.down
  · exact blk237.down
  · exact blk238.down
  · exact blk239.down
  · exact blk240.down
  · exact blk241.down
  · exact blk242.down
  · exact blk243.down
  · exact blk244.down
  · exact blk245.down
  · exact blk246.down
  · exact blk247.down
  · exact blk248.down
  · exact blk249.down
  · exact blk250.down
  · exact blk251.down
  · exact blk252.down
  · exact blk253.down
  · exact blk254.down
  · exact blk255.down
  · exact blk256.down
  · exact blk257.down
  · exact blk258.down
  · exact blk259.down
  · exact blk260.down
  · exact blk261.down
  · exact blk262.down
  · exact blk263.down
  · exact blk264.down
  · exact blk265.down
  · exact blk266.down
  · exact blk267.down
  · exact blk268.down
  · exact blk269.down
  · exact blk270.down
  · exact blk271.down
  · exact blk272.down
  · exact blk273.down
  · exact blk274.down
  · exact blk275.down
  · exact blk276.down
  · exact blk277.down
  · exact blk278.down
  · exact blk279.down
  · exact blk280.down
  · exact blk281.down
  · exact blk282.down
  · exact blk283.down
  · exact blk284.down
  · exact blk285.down
  · exact blk286.down
  · exact blk287.down
  · exact blk288.down
  · exact blk289.down
  · exact blk290.down
  · exact blk291.down
  · exact blk292.down
  · exact blk293.down
  · exact blk294.down
  · exact blk295.down
  · exact blk296.down
  · exact blk297.down
  · exact blk298.down
  · exact blk299.down
  · exact blk300.down
  · exact blk301.down
  · exact blk302.down
  · exact blk303.down
  · exact blk304.down
  · exact blk305.down
  · exact blk306.down
  · exact blk307.down
  · exact blk308.down
  · exact blk309.down
  · exact blk310.down
  · exact blk311.down
  · exact blk312.down
  · exact blk313.down
  · exact blk314.down
  · exact blk315.down
  · exact blk316.down
  · exact blk317.down
  · exact blk318.down
  · exact blk319.down
  · exact blk320.down
  · exact blk321.down
  · exact blk322.down
  · exact blk323.down
  · exact blk324.down
  · exact blk325.down
  · exact blk326.down
  · exact blk327.down
  · exact blk328.down
  · exact blk329.down
  · exact blk330.down
  · exact blk331.down
  · exact blk332.down
  · exact blk333.down
  · exact blk334.down
  · exact blk335.down
  · exact blk336.down
  · exact blk337.down
  · exact blk338.down
  · exact blk339.down
  · exact blk340.down
  · exact blk341.down
  · exact blk342.down
  · exact blk343.down
  · exact blk344.down
  · exact blk345.down
  · exact blk346.down
  · exact blk347.down
  · exact blk348.down
  · exact blk349.down
  · exact blk350.down
  · exact blk351.down
  · exact blk352.down
  · exact blk353.down
  · exact blk354.down
  · exact blk355.down
  · exact blk356.down
  · exact blk357.down
  · exact blk358.down
  · exact blk359.down
  · exact blk360.down
  · exact blk361.down
  · exact blk362.down
  · exact blk363.down
  · exact blk364.down
  · exact blk365.down
  · exact blk366.down
  · exact blk367.down
  · exact blk368.down
  · exact blk369.down
  · exact blk370.down
  · exact blk371.down
  · exact blk372.down
  · exact blk373.down
  · exact blk374.down
  · exact blk375.down
  · exact blk376.down
  · exact blk377.down
  · exact blk378.down
  · exact blk379.down
  · exact blk380.down
  · exact blk381.down
  · exact blk382.down
  · exact blk383.down
  · exact blk384.down
  · exact blk385.down
  · exact blk386.down
  · exact blk387.down
  · exact blk388.down
  · exact blk389.down
  · exact blk390.down
  · exact blk391.down
  · exact blk392.down
  · exact blk393.down
  · exact blk394.down
  · exact blk395.down
  · exact blk396.down
  · exact blk397.down
  · exact blk398.down
  · exact blk399.down
  · exact blk400.down
  · exact blk401.down
  · exact blk402.down
  · exact blk403.down
  · exact blk404.down
  · exact blk405.down
  · exact blk406.down
  · exact blk407.down
  · exact blk408.down
  · exact blk409.down
  · exact blk410.down
  · exact blk411.down
  · exact blk412.down
  · exact blk413.down
  · exact blk414.down
  · exact blk415.down
  · exact blk416.down
  · exact blk417.down
  · exact blk418.down
  · exact blk419.down
  · exact blk420.down
  · exact blk421.down
  · exact blk422.down
  · exact blk423.down
  · exact blk424.down
  · exact blk425.down
  · exact blk426.down
  · exact blk427.down
  · exact blk428.down
  · exact blk429.down
  · exact blk430.down
  · exact blk431.down
  · exact blk432.down
  · exact blk433.down
  · exact blk434.down
  · exact blk435.down
  · exact blk436.down
  · exact blk437.down
  · exact blk438.down
  · exact blk439.down
  · exact blk440.down
  · exact blk441.down
  · exact blk442.down
  · exact blk443.down
  · exact blk444.down
  · exact blk445.down
  · exact blk446.down
  · exact blk447.down
  · exact blk448.down
  · exact blk449.down
  · exact blk450.down
  · exact blk451.down
  · exact blk452.down
  · exact blk453.down
  · exact blk454.down
  · exact blk455.down
  · exact blk456.down
  · exact blk457.down
  · exact blk458.down
  · exact blk459.down
  · exact blk460.down
  · exact blk461.down
  · exact blk462.down
  · exact blk463.down
  · exact blk464.down
  · exact blk465.down
  · exact blk466.down
  · exact blk467.down
  · exact blk468.down
  · exact blk469.down
  · exact blk470.down
  · exact blk471.down
  · exact blk472.down
  · exact blk473.down
  · exact blk474.down
  · exact blk475.down
  · exact blk476.down
  · exact blk477.down
  · exact blk478.down
  · exact blk479.down
  · exact blk480.down
  · exact blk481.down
  · exact blk482.down
  · exact blk483.down
  · exact blk484.down
  · exact blk485.down
  · exact blk486.down
  · exact blk487.down
  · exact blk488.down
  · exact blk489.down
  · exact blk490.down
  · exact blk491.down
  · exact blk492.down
  · exact blk493.down
  · exact blk494.down
  · exact blk495.down
  · exact blk496.down
  · exact blk497.down
  · exact blk498.down
  · exact blk499.down
  · exact blk500.down
  · exact blk501.down
  · exact blk502.down
  · exact blk503.down
  · exact blk504.down
  · exact blk505.down
  · exact blk506.down
  · exact blk507.down
  · exact blk508.down
  · exact blk509.down
  · exact blk510.down
  · exact blk511.down
  · exact blk512.down
  · exact blk513.down
  · exact blk514.down
  · exact blk515.down
  · exact blk516.down
  · exact blk517.down
  · exact blk518.down
  · exact blk519.down
  · exact blk520.down
  · exact blk521.down
  · exact blk522.down
  · exact blk523.down
  · exact blk524.down
  · exact blk525.down
  · exact blk526.down
  · exact blk527.down
  · exact blk528.down
  · exact blk529.down
  · exact blk530.down
  · exact blk531.down
  · exact blk532.down
  · exact blk533.down
  · exact blk534.down
  · exact blk535.down
  · exact blk536.down
  · exact blk537.down
  · exact blk538.down
  · exact blk539.down
  · exact blk540.down
  · exact blk541.down
  · exact blk542.down
  · exact blk543.down
  · exact blk544.down
  · exact blk545.down
  · exact blk546.down
  · exact blk547.down
  · exact blk548.down
  · exact blk549.down
  · exact blk550.down
  · exact blk551.down
  · exact blk552.down
  · exact blk553.down
  · exact blk554.down
  · exact blk555.down
  · exact blk556.down
  · exact blk557.down
  · exact blk558.down
  · exact blk559.down
  · exact blk560.down
  · exact blk561.down
  · exact blk562.down
  · exact blk563.down
  · exact blk564.down

end E985

theorem OMA.solution : OMA.R_Erdos985_erdos_985_R1_H2_R1_H2_R1_H1_R1.H3 := by
  intro p hp hlo hhi h4
  have hs := pred_even hp h4
  exact E985.cover32768 (lo0 := 62972161) (B := 565) (by norm_num) E985.all_blk hp (by omega) (by omega) (by omega) h4
