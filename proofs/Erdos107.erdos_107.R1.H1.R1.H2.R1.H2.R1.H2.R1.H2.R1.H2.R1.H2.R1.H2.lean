import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Credit: @sashaMSU
-- The clause encoding and resolution checker are by @fastnormal1.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/31dc72cc5935c7f009e12d46b3536e39df3fffd8/proofs/Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H3.R1.H2.lean

/-! This signotope branch is closed by a kernel-checked resolution certificate. -/

namespace CC107Cert

abbrev Lit := Nat × Bool
abbrev Clause := List Lit

def flip (l : Lit) : Lit := (l.1, !l.2)
def Holds (v : Nat → Bool) (l : Lit) : Prop := v l.1 = l.2
def Sat (v : Nat → Bool) (c : Clause) : Prop := ∃ l ∈ c, Holds v l

abbrev P := Fin 16
abbrev Table := P → P → P → Bool

/- Increasing triples occupy the first 560 indices. The remaining triples use
their ordinary base-16 address plus 560. -/
private def encodeBlock : Nat → Nat
  | 0 => 0x1978cb865a32c1958ca86523281938c9864a3241918c886423200340c7863a31c18d8c6863231818b8c5862a3141898c48622310033819861a30c1858c286123081838c1860a3041818c0860230003281900c62fc17d8be85f22f817b8bd85ea2f41798bc85e22f003101840c005f1758ba85d22e81738b985ca2e41718b885c22e002f01740b805b02d0b685b22d816b8b585aa2d41698b485a22d002c81600ae05602a81505922c81638b1858a2c41618b085822c002981480a2050027813809a2b815b8ad856a2b41598ac85622b0026012c094049024011c08c0451538a9854a2a41518a885422a0022010c08404102000fc07c03d01e0a5852a2941498a4852229001d80e807203801b80d806a03401980c850a2841418a0850228001880c005e02e01680b005602a01480a004e27413989c84e22700130094048023011008404001f00f007403801b13189884c226000d006403001700b0054028013009004402000f00709484a2250006803001600a004802000e0060028010006002000800048224011f88f847a23c11d88e847223811b88d846a23411988c8462230
  | 1 => 0x21790b885a42c21590a8852428213909884a4242119088842420061907883a41c20d906883241820b905882a4142099048822410061030481a40c2059028812408203901880a404201900880240006002fc17c3fc1fd8fe87f23f81fb8fd87ea3f41f98fc87e23f005e82f01760ba1f58fa87d23e81f38f987ca3e41f18f887c23e005c82e016e0b605a8f687b23d81eb8f587aa3d41e98f487a23d005a02cc1640b105802bc7923c81e38f1878a3c41e18f087823c005702b41580ab05502a41503b81db8ed876a3b41d98ec87623b0053829814a0a405182881420a01d38e9874a3a41d18e887423a004f827813a09c04d826813209804b8e5872a3941c98e4872239004b0254128093049024412008f047023470a3841c18e08702380046022c114089044021c10c085042020c1043741b98dc86e237004082000fe07e03e81f00f607a03c81e00ee0761b18d886c236003a81d00e607203881c00de06e03681b00d606a0348d486a23501a78d3869a34c1a58d286923481a38d1868a3441a18d0868234019f8cf867a33c19d8ce867233819b8cd866a3341998cc8662330
  | 2 => 0x29794b8a5a52c29594a8a525282939498a4a5242919488a425200889478a3a51c28d9468a3251828b9458a2a5142899448a22510088043ca1a50c2859428a125082839418a0a5042819408a0250008704342184fc27d93e89f24f827b93d89ea4f427993c89e24f0085842821210827593a89d24e827393989ca4e427193889c24e0083841820a10408193689b24d826b93589aa4d426993489a24d008104042000ff07f03f49924c8263931898a4c426193089824c007e03ec1f40f907c03dc1ec4b825b92d896a4b425992c89624b007a83d01e60f207883c01de0ee253929894a4a425192889424a007683b01d60ea07483a01ce0e6072925892a4942499248922490072038c1c40e1070037c1bc0dd06e036c90a484241920890248006d03641b00d706b03541a80d306903441a047423991c88e2470067833819a0cc06583281920c8063831818a0c423191888c246022f91788ba45c22d91688b245822b91588aa45422991488a2450227913889a44c2259128892448223911888a444221910888244021f90f887a43c21d90e887243821b90d886a43421990c8862430
  | 3 => 0x31798b8c5a62c31598a8c526283139898c4a6243119888c426200a99878c3a61c30d9868c3261830b9858c2a6143099848c226100a90544c1a60c3059828c126083039818c0a6043019808c026000a8053c29c5fc2fd97e8bf25f82fb97d8bea5f42f997c8be25f00a6853029614a2f597a8bd25e82f39798bca5e42f19788bc25e00a4852028e1460a29768bb25d82eb9758baa5d42e99748ba25d00a2050c2841410a004fcb925c82e39718b8a5c42e19708b825c009f04f427813b09d04e42705b82db96d8b6a5b42d996c8b625b009b84d826a13409984c82621302d39698b4a5a42d19688b425a009784b825a12c09584a82521280939658b2a5942c99648b225900930494248123091048424011f08f0474b0a5842c19608b0258008e046c23411908c045c22c11508a044c2245742b995c8ae25702b795b8ada56c2b595a8ad25682b39598aca5642b19588ac25602af9578aba55c2ad9568ab25582ab9558aaa5542a99548aa25502a79538a9a54c2a59528a925482a39518a8a5442a19508a8254029f94f8a7a53c29d94e8a7253829b94d8a6a53429994c8a62530
  | 4 => 0x3979cb8e5a72c3959ca8e527283939c98e4a7243919c88e427200c51c78e3a71c38d9c68e3271838b9c58e2a7143899c48e227100c48620e1a70c3859c28e127083839c18e0a7043819c08e027000c3861830a6fc37d9be8df26f837b9bd8dea6f43799bc8de26f00c2060c3041813759ba8dd26e83739b98dca6e43719b88dc26e00c005fc2fc17d0be1b68db26d836b9b58daa6d43699b48da26d00bd85e82f21780bb85d8d926c83639b18d8a6c43619b08d826c00ba85d02e61720b885c02de6b835b9ad8d6a6b43599ac8d626b00b705b42d816b0b505a42d01673539a98d4a6a43519a88d426a00b305942c81630b105842c015f0af1a58d2a6943499a48d226900ae85702b615a0ac85602ae1560aa8550d0a6843419a08d0268033f99f8cfa67c33d99e8cf267833b99d8cea67433999c8ce267033799b8cda66c33599a8cd26683339998cca6643319988cc266032f9978cba65c32d9968cb265832b9958caa6543299948ca26503279938c9a64c3259928c926483239918c8a6443219908c8264031f98f8c7a63c31d98e8c7263831b98d8c6a63431998c8c62630
  | 5 => 0x417a0b905a82c415a0a9052828413a09904a824411a0890428200dba07903a81c40da06903281840ba05902a814409a0490228100db06d501a80c405a029012808403a01900a804401a0090028000da06cc3647fc3fd9fe8ff27f83fb9fd8fea7f43f99fc8fe27f00d886c035e1ae3f59fa8fd27e83f39f98fca7e43f19f88fc27e00d686b03561aa0d49f68fb27d83eb9f58faa7d43e99f48fa27d00d4069c34c1a50d2068cf927c83e39f18f8a7c43e19f08f827c00d1068434019f0cf06743387b83db9ed8f6a7b43d99ec8f627b00cd86683321980cb865832a1943d39e98f4a7a43d19e88f427a00c986483221900c7863831a18c0c59e58f2a7943c99e48f227903c79e38f1a78c3c59e28f127883c39e18f0a7843c19e08f027803bf9df8efa77c3bd9de8ef27783bb9dd8eea7743b99dc8ee27703b79db8eda76c3b59da8ed27683b39d98eca7643b19d88ec27603af9d78eba75c3ad9d68eb27583ab9d58eaa7543a99d48ea27503a79d38e9a74c3a59d28e927483a39d18e8a7443a19d08e8274039f9cf8e7a73c39d9ce8e7273839b9cd8e6a7343999cc8e62730
  | 6 => 0x497a4b925a92c495a4a9252928493a49924a924491a4892429200eda47923a91c48da46923291848ba45922a914489a4492229100ed076521a90c485a429212908483a41920a904481a4092029000ec075c3ac8fc47da3e91f28f847ba3d91ea8f4479a3c91e28f00ea87503a61d2475a3a91d28e8473a3991ca8e4471a3891c28e00e8874039e1ce0e6a3691b28d846ba3591aa8d4469a3491a28d00e6072c3941c90e4071d1928c8463a31918a8c4461a3091828c00e307143881c30e107043808b845ba2d916a8b4459a2c91628b00df86f837a1bc0dd86e83721b8453a29914a8a4451a2891428a044fa27913a89c44da26913289844ba25912a894449a249122890447a23911a88c445a229112888443a21910a884441a20910288043fa1f90fa87c43da1e90f287843ba1d90ea874439a1c90e2870437a1b90da86c435a1a90d2868433a1990ca864431a1890c286042fa1790ba85c42da1690b285842ba1590aa854429a1490a2850427a13909a84c425a129092848423a11908a844421a10908284041fa0f907a83c41da0e907283841ba0d906a834419a0c9062830
  | 7 => 0x517a8b945aa2c515a8a9452a28513a89944aa24511a889442a200fba87943aa1c50da869432a1850ba85942aa14509a849422a100fb07d541aa0c505a829412a08503a81940aa04501a809402a000fa07cc3e49fc4fda7e93f29f84fba7d93ea9f44f9a7c93e29f00f887c03de1ee4f5a7a93d29e84f3a7993ca9e44f1a7893c29e00f687b03d61ea0f4a7693b29d84eba7593aa9d44e9a7493a29d00f4079c3cc1e50f2078d3929c84e3a71938a9c44e1a7093829c00f107843c01df0ef07743b89b84dba6d936a9b44d9a6c93629b04d7a6b935a9ac4d5a6a93529a84d3a69934a9a44d1a6893429a04cfa67933a99c4cda6693329984cba65932a9944c9a6493229904c7a63931a98c4c5a6293129884c3a61930a9844c1a6093029804bfa5f92fa97c4bda5e92f29784bba5d92ea9744b9a5c92e29704b7a5b92da96c4b5a5a92d29684b3a5992ca9644b1a5892c29604afa5792ba95c4ada5692b29584aba5592aa9544a9a5492a29504a7a53929a94c4a5a5292929484a3a51928a9444a1a50928294049fa4f927a93c49da4e927293849ba4d926a934499a4c9262930
  | 8 => 0x597acb965ab2c595aca9652b28593ac9964ab24591ac89642b201062c7963ab1c58dac69632b1858bac5962ab14589ac49622b10105882961ab0c585ac29612b08583ac1960ab04581ac09602b00104882040eafc57dabe95f2af857babd95eaaf4579abc95e2af01030814408203575aba95d2ae8573ab995caae4571ab895c2ae010108044001ff0ff2b695b2ad856bab595aaad4569ab495a2ad00fe87f03f61fa0fc87e1592ac8563ab1958aac4561ab09582ac055faaf957aabc55daae9572ab855baad956aab4559aac9562ab0557aab955aaac555aaa9552aa8553aa9954aaa4551aa89542aa054faa7953aa9c54daa69532a9854baa5952aa94549aa49522a90547aa3951aa8c545aa29512a88543aa1950aa84541aa09502a8053fa9f94faa7c53da9e94f2a7853ba9d94eaa74539a9c94e2a70537a9b94daa6c535a9a94d2a68533a9994caa64531a9894c2a6052fa9794baa5c52da9694b2a5852ba9594aaa54529a9494a2a50527a93949aa4c525a929492a48523a91948aa44521a909482a4051fa8f947aa3c51da8e9472a3851ba8d946aa34519a8c9462a30
  | 9 => 0x617b0b985ac2c615b0a9852c28613b09984ac24611b089842c2010db07983ac1c60db069832c1860bb05982ac14609b049822c1010d086581ac0c605b029812c08603b01980ac04601b009802c0010c085c42cbfc5fdafe97f2bf85fbafd97eabf45f9afc97e2bf010a88504262125f5afa97d2be85f3af997cabe45f1af897c2be0108884041e20e106af697b2bd85ebaf597aabd45e9af497a2bd05e7af3979abcc5e5af29792bc85e3af1978abc45e1af09782bc05dfaef977abbc5ddaee9772bb85dbaed976abb45d9aec9762bb05d7aeb975abac5d5aea9752ba85d3ae9974aba45d1ae89742ba05cfae7973ab9c5cdae69732b985cbae5972ab945c9ae49722b905c7ae3971ab8c5c5ae29712b885c3ae1970ab845c1ae09702b805bfadf96fab7c5bdade96f2b785bbadd96eab745b9adc96e2b705b7adb96dab6c5b5ada96d2b685b3ad996cab645b1ad896c2b605afad796bab5c5adad696b2b585abad596aab545a9ad496a2b505a7ad3969ab4c5a5ad29692b485a3ad1968ab445a1ad09682b4059facf967ab3c59dace9672b3859bacd966ab34599acc9662b30
  | 10 => 0x697b4b9a5ad2c695b4a9a52d28693b499a4ad24691b489a42d20112b479a3ad1c68db469a32d1868bb459a2ad14689b449a22d10112088da1ad0c685b429a12d08683b419a0ad04681b409a02d001110884440cfc67db3e99f2cf867bb3d99eacf4679b3c99e2cf010f887843a21c675b3a99d2ce8673b3999cace4671b3899c2ce066fb3799bacdc66db3699b2cd866bb3599aacd4669b3499a2cd0667b33999accc665b329992cc8663b31998acc4661b309982cc065fb2f997acbc65db2e9972cb865bb2d996acb4659b2c9962cb0657b2b995acac655b2a9952ca8653b29994aca4651b289942ca064fb27993ac9c64db269932c9864bb25992ac94649b249922c90647b23991ac8c645b229912c88643b21990ac84641b209902c8063fb1f98fac7c63db1e98f2c7863bb1d98eac74639b1c98e2c70637b1b98dac6c635b1a98d2c68633b1998cac64631b1898c2c6062fb1798bac5c62db1698b2c5862bb1598aac54629b1498a2c50627b13989ac4c625b129892c48623b11988ac44621b109882c4061fb0f987ac3c61db0e9872c3861bb0d986ac34619b0c9862c30
  | 11 => 0x717b8b9c5ae2c715b8a9c52e28713b899c4ae24711b889c42e20115b879c3ae1c70db869c32e1870bb859c2ae14709b849c22e1011508a5c1ae0c705b829c12e08703b819c0ae04701b809c02e00114089c44cdfc6fdb7e9bf2df86fbb7d9beadf46f9b7c9be2df06f7b7b9bdadec6f5b7a9bd2de86f3b799bcade46f1b789bc2de06efb779bbaddc6edb769bb2dd86ebb759baadd46e9b749ba2dd06e7b739b9adcc6e5b729b92dc86e3b719b8adc46e1b709b82dc06dfb6f9b7adbc6ddb6e9b72db86dbb6d9b6adb46d9b6c9b62db06d7b6b9b5adac6d5b6a9b52da86d3b699b4ada46d1b689b42da06cfb679b3ad9c6cdb669b32d986cbb659b2ad946c9b649b22d906c7b639b1ad8c6c5b629b12d886c3b619b0ad846c1b609b02d806bfb5f9afad7c6bdb5e9af2d786bbb5d9aead746b9b5c9ae2d706b7b5b9adad6c6b5b5a9ad2d686b3b599acad646b1b589ac2d606afb579abad5c6adb569ab2d586abb559aaad546a9b549aa2d506a7b539a9ad4c6a5b529a92d486a3b519a8ad446a1b509a82d4069fb4f9a7ad3c69db4e9a72d3869bb4d9a6ad34699b4c9a62d30
  | 12 => 0x797bcb9e5af2c795bca9e52f28793bc99e4af24791bc89e42f201173c79e3af1c78dbc69e32f1878bbc59e2af14789bc49e22f1011688b1e1af0c785bc29e12f08783bc19e0af04781bc09e02f0077fbbf9dfaefc77dbbe9df2ef877bbbd9deaef4779bbc9de2ef0777bbb9ddaeec775bba9dd2ee8773bb99dcaee4771bb89dc2ee076fbb79dbaedc76dbb69db2ed876bbb59daaed4769bb49da2ed0767bb39d9aecc765bb29d92ec8763bb19d8aec4761bb09d82ec075fbaf9d7aebc75dbae9d72eb875bbad9d6aeb4759bac9d62eb0757bab9d5aeac755baa9d52ea8753ba99d4aea4751ba89d42ea074fba79d3ae9c74dba69d32e9874bba59d2ae94749ba49d22e90747ba39d1ae8c745ba29d12e88743ba19d0ae84741ba09d02e8073fb9f9cfae7c73db9e9cf2e7873bb9d9ceae74739b9c9ce2e70737b9b9cdae6c735b9a9cd2e68733b999ccae64731b989cc2e6072fb979cbae5c72db969cb2e5872bb959caae54729b949ca2e50727b939c9ae4c725b929c92e48723b919c8ae44721b909c82e4071fb8f9c7ae3c71db8e9c72e3871bb8d9c6ae34719b8c9c62e30
  | 13 => 0x817c0ba05b02c815c0aa053028813c09a04b024811c08a043020117c07a03b01c80dc06a03301880bc05a02b014809c04a023010807c03a01b00c805c02a013008803c01a00b004801c00a0030007ffbff9ffaffc7fdbfe9ff2ff87fbbfd9feaff47f9bfc9fe2ff07f7bfb9fdafec7f5bfa9fd2fe87f3bf99fcafe47f1bf89fc2fe07efbf79fbafdc7edbf69fb2fd87ebbf59faafd47e9bf49fa2fd07e7bf39f9afcc7e5bf29f92fc87e3bf19f8afc47e1bf09f82fc07dfbef9f7afbc7ddbee9f72fb87dbbed9f6afb47d9bec9f62fb07d7beb9f5afac7d5bea9f52fa87d3be99f4afa47d1be89f42fa07cfbe79f3af9c7cdbe69f32f987cbbe59f2af947c9be49f22f907c7be39f1af8c7c5be29f12f887c3be19f0af847c1be09f02f807bfbdf9efaf7c7bdbde9ef2f787bbbdd9eeaf747b9bdc9ee2f707b7bdb9edaf6c7b5bda9ed2f687b3bd99ecaf647b1bd89ec2f607afbd79ebaf5c7adbd69eb2f587abbd59eaaf547a9bd49ea2f507a7bd39e9af4c7a5bd29e92f487a3bd19e8af447a1bd09e82f4079fbcf9e7af3c79dbce9e72f3879bbcd9e6af34799bcc9e62f30
  | 14 => 0x897c4ba25b12c895c4aa253128893c49a24b124891c48a24312088fc47a23b11c88dc46a23311888bc45a22b114889c44a223110887c43a21b10c885c42a213108883c41a20b104881c40a20310087fc3fa1fb0fc87dc3ea1f30f887bc3da1eb0f4879c3ca1e30f0877c3ba1db0ec875c3aa1d30e8873c39a1cb0e4871c38a1c30e086fc37a1bb0dc86dc36a1b30d886bc35a1ab0d4869c34a1a30d0867c33a19b0cc865c32a1930c8863c31a18b0c4861c30a1830c085fc2fa17b0bc85dc2ea1730b885bc2da16b0b4859c2ca1630b0857c2ba15b0ac855c2aa1530a8853c29a14b0a4851c28a1430a084fc27a13b09c84dc26a13309884bc25a12b094849c24a123090847c23a11b08c845c22a113088843c21a10b084841c20a10308083fc1fa0fb07c83dc1ea0f307883bc1da0eb074839c1ca0e3070837c1ba0db06c835c1aa0d3068833c19a0cb064831c18a0c306082fc17a0bb05c82dc16a0b305882bc15a0ab054829c14a0a3050827c13a09b04c825c12a093048823c11a08b044821c10a08304081fc0fa07b03c81dc0ea07303881bc0da06b034819c0ca063030
  | 15 => 0x917c8ba45b22c915c8aa453228913c89a44b224911c88a44322090fc87a43b21c90dc86a43321890bc85a42b214909c84a423210907c83a41b20c905c82a413208903c81a40b204901c80a4032008ffc7fa3fb1fc8fdc7ea3f31f88fbc7da3eb1f48f9c7ca3e31f08f7c7ba3db1ec8f5c7aa3d31e88f3c79a3cb1e48f1c78a3c31e08efc77a3bb1dc8edc76a3b31d88ebc75a3ab1d48e9c74a3a31d08e7c73a39b1cc8e5c72a3931c88e3c71a38b1c48e1c70a3831c08dfc6fa37b1bc8ddc6ea3731b88dbc6da36b1b48d9c6ca3631b08d7c6ba35b1ac8d5c6aa3531a88d3c69a34b1a48d1c68a3431a08cfc67a33b19c8cdc66a3331988cbc65a32b1948c9c64a3231908c7c63a31b18c8c5c62a3131888c3c61a30b1848c1c60a3031808bfc5fa2fb17c8bdc5ea2f31788bbc5da2eb1748b9c5ca2e31708b7c5ba2db16c8b5c5aa2d31688b3c59a2cb1648b1c58a2c31608afc57a2bb15c8adc56a2b31588abc55a2ab1548a9c54a2a31508a7c53a29b14c8a5c52a2931488a3c51a28b1448a1c50a28314089fc4fa27b13c89dc4ea27313889bc4da26b134899c4ca263130
  | _ => 0

private def decodeBlock : Nat → Nat
  | 0 => 0x13d13c13b13a13913813713613513412f12e12d12c12b12a1291281271261251241230ef0df0de0cf0ce0cd0bf0be0bd0bc0af0ae0ad0ac0ab09f09e09d09c09b09a08f08e08d08c08b08a08907f07e07d07c07b07a07907806f06e06d06c06b06a06906806705f05e05d05c05b05a05905805705604f04e04d04c04b04a04904804704604503f03e03d03c03b03a03903803703603503402f02e02d02c02b02a02902802702602502402301f01e01d01c01b01a019018017016015014013012
  | 1 => 0x29c29b29a28f28e28d28c28b28a28927f27e27d27c27b27a27927826f26e26d26c26b26a26926826725f25e25d25c25b25a25925825725624f24e24d24c24b24a24924824724624523f23e23d23c23b23a2392382372362352341ef1df1de1cf1ce1cd1bf1be1bd1bc1af1ae1ad1ac1ab19f19e19d19c19b19a18f18e18d18c18b18a18917f17e17d17c17b17a17917816f16e16d16c16b16a16916816715f15e15d15c15b15a15915815715614f14e14d14c14b14a14914814714614513f13e
  | 2 => 0x4ae4ad4ac4ab49f49e49d49c49b49a48f48e48d48c48b48a48947f47e47d47c47b47a47947846f46e46d46c46b46a46946846745f45e45d45c45b45a4594584574563ef3df3de3cf3ce3cd3bf3be3bd3bc3af3ae3ad3ac3ab39f39e39d39c39b39a38f38e38d38c38b38a38937f37e37d37c37b37a37937836f36e36d36c36b36a36936836735f35e35d35c35b35a35935835735634f34e34d34c34b34a3493483473463452ef2df2de2cf2ce2cd2bf2be2bd2bc2af2ae2ad2ac2ab29f29e29d
  | 3 => 0x8ac8ab89f89e89d89c89b89a7ef7df7de7cf7ce7cd7bf7be7bd7bc7af7ae7ad7ac7ab79f79e79d79c79b79a78f78e78d78c78b78a7896ef6df6de6cf6ce6cd6bf6be6bd6bc6af6ae6ad6ac6ab69f69e69d69c69b69a68f68e68d68c68b68a68967f67e67d67c67b67a6796785ef5df5de5cf5ce5cd5bf5be5bd5bc5af5ae5ad5ac5ab59f59e59d59c59b59a58f58e58d58c58b58a58957f57e57d57c57b57a57957856f56e56d56c56b56a5695685674ef4df4de4cf4ce4cd4bf4be4bd4bc4af
  | 4 => 0xdefcefcdfcdebefbdfbdebcfbcebcdaefadfadeacfaceacdabfabeabdabc9ef9df9de9cf9ce9cd9bf9be9bd9bc9af9ae9ad9ac9ab8ef8df8de8cf8ce8cd8bf8be8bd8bc8af8ae8ad
  | _ => 0

private def encode (i : Nat) : Nat :=
  (encodeBlock (i / 256) >>> (13 * (i % 256))) % 8192

private def decode (i : Nat) : Nat :=
  if i < 560 then (decodeBlock (i / 128) >>> (12 * (i % 128))) % 4096 else i - 560

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem decode_encode : ∀ i : Fin 4096, decode (encode i.val) = i.val := by
  decide +kernel

def turn (a b c : P) : Nat := encode (256*a.val + 16*b.val + c.val)
def digit (n : Nat) : P := ⟨n%16, Nat.mod_lt _ (by decide)⟩
def value (g : Table) (n : Nat) : Bool :=
  let x := decode n
  g (digit (x/256)) (digit (x/16)) (digit x)
def lt (x y : P) : Bool := Nat.blt x.val y.val

theorem lt_sound {x y : P} (h : lt x y = true) : x < y :=
  @Nat.le_of_ble_eq_true (x.val + 1) y.val h

theorem value_turn (g : Table) (a b c : P) : value g (turn a b c) = g a b c := by
  have ha := a.isLt
  have hb := b.isLt
  have hc := c.isLt
  have he := decode_encode ⟨256*a.val + 16*b.val + c.val, by omega⟩
  change decode (encode (256*a.val + 16*b.val + c.val)) = _ at he
  unfold value turn
  dsimp only
  rw [he]
  congr 1 <;> apply Fin.ext <;> simp only [digit] <;> omega

def stripe (x y z : Nat) : List Clause :=
  [[(x,false),(y,true),(z,false)],[(x,true),(y,false),(z,true)]]

def quads (a b c d : P) : List Clause :=
  let x := turn a b c; let y := turn a b d; let z := turn a c d; let w := turn b c d
  stripe x y z ++ stripe x y w ++ stripe x z w ++ stripe y z w

def trueRow : Clause := [(0,true),(0,false)]

def pins : List Clause := [
  [(440, true)],
  [(476, true)],
  [(0, true), (105, true), (196, true)],
  [(550, true), (556, true), (559, true)],
  [(340, true), (525, true)],
  [(340, false)],
  [(105, false), (550, false)],
  [(105, true)],
  [(510, false), (361, false)],
  [(510, true)]
]

def premise (code : Nat) : Clause :=
  let tag := code % 16
  let a := digit (code >>> 4)
  let b := digit (code >>> 8)
  let c := digit (code >>> 12)
  let d := digit (code >>> 16)
  let e := digit (code >>> 20)
  let f := digit (code >>> 24)
  if Nat.beq tag 15 then pins[code/16]?.getD trueRow
  else if Nat.blt tag 8 then
    (if lt a b && (lt b c && lt c d) then (quads a b c d)[tag]?.getD trueRow else trueRow)
  else if Nat.beq tag 8 then
    (if lt a b && (lt b c && (lt c d && lt d e)) then
      [(turn a b c,false),(turn b c d,false),(turn c d e,false)] else trueRow)
  else if Nat.beq tag 9 then
    (if lt a b && (lt b c && (lt c d && (lt d e && lt e f))) then
      [(turn a b c,true),(turn b c d,true),(turn c d e,true),(turn d e f,true)] else trueRow)
  else if Nat.beq tag 10 then
    (if lt a b && (lt b c && (lt c d && (lt a e && (lt e f && lt f d)))) then
      [(turn a b c,false),(turn b c d,false),(turn a e f,true),(turn e f d,true)] else trueRow)
  else if Nat.beq tag 11 then
    (if lt a b && (lt b c && (lt a d && (lt d e && (lt e f && lt f c)))) then
      [(turn a b c,false),(turn a d e,true),(turn d e f,true),(turn e f c,true)] else trueRow)
  else trueRow

theorem trueRow_sat (v) : Sat v trueRow := by
  cases h : v 0 <;> simp_all [Sat, Holds, trueRow]

theorem read_sat {v} {db : List Clause} (hm : ∀ c ∈ db, Sat v c) (i : Nat) :
    Sat v (db[i]?.getD trueRow) := by
  cases h : db[i]? with
  | none => exact trueRow_sat v
  | some c => exact hm c (List.mem_of_getElem? h)

def Packet (g : Table) : Prop := ∀ a b c d : P, a < b → b < c → c < d →
    (g a b c = g a b d ∧ g a b d = g a c d) ∨
    (g a b c = g a b d ∧ g a c d = g b c d) ∨
    (g a b d = g a c d ∧ g a c d = g b c d)

theorem quads_sat {g : Table} (hp : Packet g) {a b c d : P} (ab : a < b) (bc : b < c)
    (cd : c < d) : ∀ r ∈ quads a b c d, Sat (value g) r := by
  have pa := hp a b c d ab bc cd
  intro r h
  simp only [quads, stripe, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false] at h
  revert pa
  rcases h with h|h|h|h|h|h|h|h <;> subst r <;>
    simp only [Sat, Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
      exists_eq_left, value_turn] <;>
    cases g a b c <;> cases g a b d <;> cases g a c d <;> cases g b c d <;> decide

theorem clause_of {v : Nat → Bool} {c : Clause} (h : (∀ l ∈ c, v l.1 = !l.2) → False) :
    Sat v c := by
  refine Classical.byContradiction fun hn => h ?_
  intro l hl
  obtain ⟨i, t⟩ := l
  have hne : v i ≠ t := fun e => hn ⟨(i, t), hl, e⟩
  cases hv : v i <;> cases t <;> first | rfl | exact absurd hv hne

theorem premise_sat {g : Table} (hp : Packet g) (hg : ∀ r ∈ pins, Sat (value g) r)
    (n5 : ∀ a b c d e : P, a < b → b < c → c < d → d < e →
      ¬ (g a b c = true ∧ g b c d = true ∧ g c d e = true))
    (n6 : ∀ a b c d e f : P, a < b → b < c → c < d → d < e → e < f →
      ¬ (g a b c = false ∧ g b c d = false ∧ g c d e = false ∧ g d e f = false))
    (n44 : ∀ a b x y u v : P, a < x → x < y → y < b → a < u → u < v → v < b →
      ¬ (g a x y = true ∧ g x y b = true ∧ g a u v = false ∧ g u v b = false))
    (n35 : ∀ a b x u v w : P, a < x → x < b → a < u → u < v → v < w → w < b →
      ¬ (g a x b = true ∧ g a u v = false ∧ g u v w = false ∧ g v w b = false))
    (code : Nat) : Sat (value g) (premise code) := by
  unfold premise
  dsimp only
  split
  · exact read_sat hg _
  split
  · split
    next h =>
      simp only [Bool.and_eq_true] at h
      exact read_sat (quads_sat hp (lt_sound h.1) (lt_sound h.2.1) (lt_sound h.2.2)) _
    next => exact trueRow_sat _
  split
  · split
    next h =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨h1, h2, h3, h4⟩ := h
      apply clause_of; intro hc; apply n5 _ _ _ _ _ (lt_sound h1) (lt_sound h2) (lt_sound h3) (lt_sound h4)
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        value_turn, Bool.not_false] at hc
      exact hc
    next => exact trueRow_sat _
  split
  · split
    next h =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨h1, h2, h3, h4, h5⟩ := h
      apply clause_of; intro hc; apply n6 _ _ _ _ _ _ (lt_sound h1) (lt_sound h2) (lt_sound h3) (lt_sound h4) (lt_sound h5)
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        value_turn, Bool.not_true] at hc
      exact hc
    next => exact trueRow_sat _
  split
  · split
    next h =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
      apply clause_of; intro hc; apply n44 _ _ _ _ _ _ (lt_sound h1) (lt_sound h2) (lt_sound h3) (lt_sound h4) (lt_sound h5) (lt_sound h6)
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        value_turn, Bool.not_true, Bool.not_false] at hc
      exact hc
    next => exact trueRow_sat _
  split
  · split
    next h =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
      apply clause_of; intro hc; apply n35 _ _ _ _ _ _ (lt_sound h1) (lt_sound h2) (lt_sound h3) (lt_sound h4) (lt_sound h5) (lt_sound h6)
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        value_turn, Bool.not_true, Bool.not_false] at hc
      exact hc
    next => exact trueRow_sat _
  exact trueRow_sat _

/- ## Clauses as bit masks -/

/-- A clause: bit `i` of `p` is the literal `value i`, bit `i` of `q` is its negation. -/
structure Cl where
  p : Nat
  q : Nat

def CSat (g : Table) (c : Cl) : Prop :=
  ∃ i, (c.p.testBit i = true ∧ value g i = true) ∨ (c.q.testBit i = true ∧ value g i = false)

def taut : Cl := ⟨1, 1⟩

theorem taut_sat (g : Table) : CSat g taut := by
  cases h : value g 0
  · exact ⟨0, Or.inr ⟨by decide, h⟩⟩
  · exact ⟨0, Or.inl ⟨by decide, h⟩⟩

theorem tb_or (x y i : Nat) : (Nat.lor x y).testBit i = (x.testBit i || y.testBit i) :=
  Nat.testBit_or x y i

theorem tb_and (x y i : Nat) : (Nat.land x y).testBit i = (x.testBit i && y.testBit i) :=
  Nat.testBit_and x y i

theorem tb_one (u i : Nat) : (Nat.shiftLeft 1 u).testBit i = decide (u = i) := by
  show (1 <<< u).testBit i = _
  rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]

def addLit (c : Cl) (l : Lit) : Cl :=
  cond l.2 ⟨Nat.lor c.p (Nat.shiftLeft 1 l.1), c.q⟩ ⟨c.p, Nat.lor c.q (Nat.shiftLeft 1 l.1)⟩

def ofClause : Clause → Cl
  | [] => ⟨0, 0⟩
  | l :: ls => addLit (ofClause ls) l

theorem addLit_mono {g : Table} {c : Cl} (l : Lit) (h : CSat g c) : CSat g (addLit c l) := by
  obtain ⟨i, hi⟩ := h
  obtain ⟨x, t⟩ := l
  refine ⟨i, ?_⟩
  cases t
  · show ((c.p).testBit i = true ∧ _) ∨ ((Nat.lor c.q (Nat.shiftLeft 1 x)).testBit i = true ∧ _)
    rw [tb_or]
    rcases hi with h | h
    · exact Or.inl h
    · exact Or.inr ⟨by rw [h.1]; rfl, h.2⟩
  · show ((Nat.lor c.p (Nat.shiftLeft 1 x)).testBit i = true ∧ _) ∨ ((c.q).testBit i = true ∧ _)
    rw [tb_or]
    rcases hi with h | h
    · exact Or.inl ⟨by rw [h.1]; rfl, h.2⟩
    · exact Or.inr h

theorem addLit_hit {g : Table} (c : Cl) (l : Lit) (h : Holds (value g) l) : CSat g (addLit c l) := by
  obtain ⟨x, t⟩ := l
  refine ⟨x, ?_⟩
  unfold Holds at h
  cases t
  · show ((c.p).testBit x = true ∧ _) ∨ ((Nat.lor c.q (Nat.shiftLeft 1 x)).testBit x = true ∧ _)
    rw [tb_or, tb_one]
    exact Or.inr ⟨by simp, h⟩
  · show ((Nat.lor c.p (Nat.shiftLeft 1 x)).testBit x = true ∧ _) ∨ ((c.q).testBit x = true ∧ _)
    rw [tb_or, tb_one]
    exact Or.inl ⟨by simp, h⟩

theorem ofClause_sat {g : Table} : ∀ (cl : Clause), Sat (value g) cl → CSat g (ofClause cl) := by
  intro cl
  induction cl with
  | nil => intro h; obtain ⟨_, hl, _⟩ := h; exact absurd hl List.not_mem_nil
  | cons l ls ih =>
    intro h
    obtain ⟨x, hx, hv⟩ := h
    show CSat g (addLit (ofClause ls) l)
    rcases List.mem_cons.mp hx with e | hx'
    · subst e; exact addLit_hit _ _ hv
    · exact addLit_mono l (ih ⟨x, hx', hv⟩)

/- ## Resolution on masks -/

theorem pow2_of_and_pred : ∀ R : Nat, R ≠ 0 → R &&& (R - 1) = 0 → ∃ u, R = 2 ^ u := by
  intro R
  induction R using Nat.strongRecOn with
  | ind R ih =>
    intro h0 h
    rcases Nat.mod_two_eq_zero_or_one R with hk | hk
    · have hR : R = 2 * (R / 2) := by omega
      have hk0 : R / 2 ≠ 0 := by omega
      have : (R / 2) &&& (R / 2 - 1) = 0 := by
        apply Nat.eq_of_testBit_eq; intro i
        have := congrArg (fun x => x.testBit (i + 1)) h
        simp only [Nat.testBit_and, Nat.zero_testBit] at this ⊢
        rw [Nat.testBit_succ, Nat.testBit_succ] at this
        rwa [show (R - 1) / 2 = R / 2 - 1 by omega] at this
      obtain ⟨u, hu⟩ := ih (R / 2) (by omega) hk0 this
      exact ⟨u + 1, by rw [hR, hu, Nat.pow_succ]; omega⟩
    · have : R / 2 = 0 := by
        apply Nat.eq_of_testBit_eq; intro i
        have := congrArg (fun x => x.testBit (i + 1)) h
        simp only [Nat.testBit_and, Nat.zero_testBit] at this ⊢
        rw [Nat.testBit_succ, Nat.testBit_succ] at this
        rw [show (R - 1) / 2 = R / 2 by omega] at this
        simpa using this
      exact ⟨0, by omega⟩

/-- the lowest set bit -/
def low (c : Nat) : Nat := Nat.xor c (Nat.land c (Nat.sub c 1))
/-- `x` is a power of two inside `c` -/
def single (c x : Nat) : Bool :=
  Nat.beq (Nat.land x (Nat.sub x 1)) 0 && (!Nat.beq x 0 && Nat.beq (Nat.land c x) x)
/-- `a` without the bits of `x` -/
def drop (a x : Nat) : Nat := Nat.xor a (Nat.land a x)

theorem tb_drop (a x i : Nat) : (drop a x).testBit i = (a.testBit i && !x.testBit i) := by
  show (a ^^^ (a &&& x)).testBit i = _
  simp only [Nat.testBit_xor, Nat.testBit_and]
  cases a.testBit i <;> cases x.testBit i <;> rfl

theorem single_bit {c x : Nat} (h : single c x = true) : ∃ u, x = 2 ^ u ∧ c.testBit u = true := by
  unfold single at h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨h1, h2, h3⟩ := h
  have hx0 : x ≠ 0 := fun e => by rw [e] at h2; exact absurd h2 (by decide)
  obtain ⟨u, hu⟩ := pow2_of_and_pred x hx0 (Nat.eq_of_beq_eq_true h1)
  refine ⟨u, hu, ?_⟩
  have h3' : Nat.land c x = x := Nat.eq_of_beq_eq_true h3
  have := congrArg (fun y => y.testBit u) h3'
  simp only [tb_and, hu, Nat.testBit_two_pow_self, Bool.and_true] at this
  exact this

/-- resolve on a variable that is positive in the first clause and negative in the second -/
theorem resolve_core {g : Table} {ap aq bp bq u : Nat} (_hau : ap.testBit u = true)
    (_hbu : bq.testBit u = true) (ha : CSat g ⟨ap, aq⟩) (hb : CSat g ⟨bp, bq⟩) :
    CSat g ⟨Nat.lor (drop ap (2 ^ u)) bp, Nat.lor aq (drop bq (2 ^ u))⟩ := by
  cases hv : value g u
  · obtain ⟨i, h | h⟩ := ha
    · have hi : u ≠ i := fun e => by subst e; rw [hv] at h; exact Bool.false_ne_true h.2
      refine ⟨i, Or.inl ⟨?_, h.2⟩⟩
      show (Nat.lor (drop ap (2 ^ u)) bp).testBit i = true
      rw [tb_or, tb_drop, Nat.testBit_two_pow, h.1]; simp [hi]
    · refine ⟨i, Or.inr ⟨?_, h.2⟩⟩
      show (Nat.lor aq (drop bq (2 ^ u))).testBit i = true
      rw [tb_or, h.1]; rfl
  · obtain ⟨i, h | h⟩ := hb
    · refine ⟨i, Or.inl ⟨?_, h.2⟩⟩
      show (Nat.lor (drop ap (2 ^ u)) bp).testBit i = true
      rw [tb_or, h.1, Bool.or_true]
    · have hi : u ≠ i := fun e => by subst e; rw [hv] at h; exact Bool.false_ne_true h.2.symm
      refine ⟨i, Or.inr ⟨?_, h.2⟩⟩
      show (Nat.lor aq (drop bq (2 ^ u))).testBit i = true
      rw [tb_or, tb_drop, Nat.testBit_two_pow, h.1]; simp [hi]

/-- Linear resolution step: the first clash, positive in `a` first. No clash keeps `a`. -/
-- The first test reads all four masks, so the kernel evaluates them here and no chain of
-- unevaluated clauses builds up.
def resolve (a b : Cl) : Cl :=
  let c1 := Nat.land a.p b.q
  let c2 := Nat.land a.q b.p
  cond (Nat.beq (Nat.lor c1 c2) 0) a
    (cond (Nat.beq c1 0)
      (let x := low c2
       cond (single c2 x) ⟨Nat.lor (drop b.p x) a.p, Nat.lor b.q (drop a.q x)⟩ taut)
      (let x := low c1
       cond (single c1 x) ⟨Nat.lor (drop a.p x) b.p, Nat.lor a.q (drop b.q x)⟩ taut))

theorem resolve_sound {g : Table} {a b : Cl} (ha : CSat g a) (hb : CSat g b) :
    CSat g (resolve a b) := by
  obtain ⟨ap, aq⟩ := a
  obtain ⟨bp, bq⟩ := b
  unfold resolve
  dsimp only
  cases Nat.beq (Nat.lor (Nat.land ap bq) (Nat.land aq bp)) 0
  case true => exact ha
  cases Nat.beq (Nat.land ap bq) 0
  · cases hs : single (Nat.land ap bq) (low (Nat.land ap bq))
    · exact taut_sat g
    · obtain ⟨u, hu, hcu⟩ := single_bit hs
      show CSat g ⟨Nat.lor (drop ap (low (Nat.land ap bq))) bp, Nat.lor aq (drop bq (low (Nat.land ap bq)))⟩
      rw [hu]
      rw [tb_and] at hcu
      simp only [Bool.and_eq_true] at hcu
      exact resolve_core hcu.1 hcu.2 ha hb
  · cases hs : single (Nat.land aq bp) (low (Nat.land aq bp))
    · exact taut_sat g
    · obtain ⟨u, hu, hcu⟩ := single_bit hs
      show CSat g ⟨Nat.lor (drop bp (low (Nat.land aq bp))) ap, Nat.lor bq (drop aq (low (Nat.land aq bp)))⟩
      rw [hu]
      rw [tb_and] at hcu
      simp only [Bool.and_eq_true] at hcu
      exact resolve_core hcu.2 hcu.1 hb ha

/- ## The clause database: a binary trie keyed by `index + 2 ^ D` -/

inductive DB where
  | e : DB
  | n : Cl → DB → DB → DB

def DB.get : DB → Nat → Cl
  | .e, _ => taut
  | .n v l r, k => cond (Nat.beq k 1) v
      (cond (Nat.beq (Nat.land k 1) 0) (DB.get l (Nat.shiftRight k 1)) (DB.get r (Nat.shiftRight k 1)))

/-- A node whose new left (right) child is evaluated before the node is built: the trie never
holds a chain of pending updates. -/
def DB.nl (v : Cl) (l r : DB) : DB :=
  match l with
  | .e => .n v .e r
  | .n a b c => .n v (.n a b c) r

def DB.nr (v : Cl) (l r : DB) : DB :=
  match r with
  | .e => .n v l .e
  | .n a b c => .n v l (.n a b c)

def DB.set : Nat → DB → Nat → Cl → DB
  | 0, t, _, _ => t
  | f + 1, .e, k, x => cond (Nat.beq k 1) (.n x .e .e)
      (cond (Nat.beq (Nat.land k 1) 0) (DB.nl taut (DB.set f .e (Nat.shiftRight k 1) x) .e)
        (DB.nr taut .e (DB.set f .e (Nat.shiftRight k 1) x)))
  | f + 1, .n v l r, k, x => cond (Nat.beq k 1) (.n x l r)
      (cond (Nat.beq (Nat.land k 1) 0) (DB.nl v (DB.set f l (Nat.shiftRight k 1) x) r)
        (DB.nr v l (DB.set f r (Nat.shiftRight k 1) x)))

def Good (g : Table) : DB → Prop
  | .e => True
  | .n v l r => CSat g v ∧ Good g l ∧ Good g r

theorem get_sat {g : Table} : ∀ (t : DB) (k : Nat), Good g t → CSat g (t.get k)
  | .e, _, _ => taut_sat g
  | .n v l r, k, h => by
    have h' : CSat g v ∧ Good g l ∧ Good g r := h
    unfold DB.get
    cases Nat.beq k 1
    · cases Nat.beq (Nat.land k 1) 0
      · exact get_sat r _ h'.2.2
      · exact get_sat l _ h'.2.1
    · exact h'.1

theorem nl_good {g : Table} {v : Cl} {l r : DB} (hv : CSat g v) (hl : Good g l) (hr : Good g r) :
    Good g (DB.nl v l r) := by
  cases l with
  | e => exact ⟨hv, trivial, hr⟩
  | n a b c => exact ⟨hv, hl, hr⟩

theorem nr_good {g : Table} {v : Cl} {l r : DB} (hv : CSat g v) (hl : Good g l) (hr : Good g r) :
    Good g (DB.nr v l r) := by
  cases r with
  | e => exact ⟨hv, hl, trivial⟩
  | n a b c => exact ⟨hv, hl, hr⟩

theorem set_good {g : Table} {x : Cl} (hx : CSat g x) :
    ∀ (f : Nat) (t : DB) (k : Nat), Good g t → Good g (DB.set f t k x)
  | 0, t, _, ht => ht
  | f + 1, .e, k, _ => by
    unfold DB.set
    cases Nat.beq k 1
    · cases Nat.beq (Nat.land k 1) 0
      · exact nr_good (taut_sat g) trivial (set_good hx f .e _ trivial)
      · exact nl_good (taut_sat g) (set_good hx f .e _ trivial) trivial
    · exact (⟨hx, trivial, trivial⟩ : CSat g x ∧ True ∧ True)
  | f + 1, .n v l r, k, h => by
    have h' : CSat g v ∧ Good g l ∧ Good g r := h
    unfold DB.set
    cases Nat.beq k 1
    · cases Nat.beq (Nat.land k 1) 0
      · exact nr_good h'.1 h'.2.1 (set_good hx f r _ h'.2.2)
      · exact nl_good h'.1 (set_good hx f l _ h'.2.1) h'.2.2
    · exact (⟨hx, h'.2.1, h'.2.2⟩ : CSat g x ∧ Good g l ∧ Good g r)

/- ## The certificate stream

A block is a number whose top set bit marks its end. Tokens are read low bits first, as groups of six
bits: five value bits and a continuation bit. Token 0 ends a derived clause, token 1 is a new premise
whose 28-bit code follows, token `v + 1` refers to the entry `v` places back. -/

def rdv : Nat → Nat → Nat → Nat → Nat × Nat
  | 0, s, v, _ => (v, s)
  | f + 1, s, v, sh =>
    cond (Nat.beq (Nat.land s 32) 0)
      (Nat.lor v (Nat.shiftLeft (Nat.land s 31) sh), Nat.shiftRight s 6)
      (rdv f (Nat.shiftRight s 6) (Nat.lor v (Nat.shiftLeft (Nat.land s 31) sh)) (sh + 5))

-- The test on the resolvent makes the kernel evaluate it at once (a tautology is replaced by `taut`).
def join (acc : Option Cl) (c : Cl) : Option Cl :=
  match acc with
  | none => some c
  | some a =>
    let r := resolve a c
    cond (Nat.beq (Nat.land r.p r.q) 0) (some r) (some taut)

def KEY : Nat := 262144

structure St where
  db : DB
  n : Nat
  acc : Option Cl
  last : Cl

def St.ok (g : Table) (t : St) : Prop :=
  Good g t.db ∧ (∀ c, t.acc = some c → CSat g c) ∧ CSat g t.last

/-- The tokens of one block. -/
def inner : Nat → St → Nat → St
  | 0, t, _ => t
  | f + 1, t, s =>
    cond (Nat.beq s 1) t
      (match rdv 8 s 0 0 with
       | (v, s') =>
         cond (Nat.beq v 0)
           (match t.acc with
            | none => inner f t s'
            | some c => inner f ⟨DB.set 20 t.db (Nat.add t.n KEY) c, t.n + 1, none, c⟩ s')
           (cond (Nat.beq v 1)
             (let c := ofClause (premise (Nat.land s' 268435455))
              inner f ⟨DB.set 20 t.db (Nat.add t.n KEY) c, t.n + 1, join t.acc c, t.last⟩
                (Nat.shiftRight s' 28))
             (inner f ⟨t.db, t.n, join t.acc (DB.get t.db (Nat.add (Nat.sub t.n (Nat.sub v 1)) KEY)),
               t.last⟩ s')))

/-- All blocks. The test on the counter makes the kernel finish a block before the next one. -/
def outer (blk : Nat → Nat) (NB F : Nat) : Nat → Nat → St → St
  | 0, _, t => t
  | f + 1, j, t =>
    cond (Nat.blt j NB)
      (let t' := inner F t (blk j)
       cond (Nat.beq t'.n 0) (outer blk NB F f (j + 1) t') (outer blk NB F f (j + 1) t'))
      t

theorem join_sat {g : Table} {acc : Option Cl} {x : Cl} (ha : ∀ c, acc = some c → CSat g c)
    (hx : CSat g x) : ∀ c, join acc x = some c → CSat g c := by
  intro c h
  cases acc with
  | none => simp only [join, Option.some.injEq] at h; subst h; exact hx
  | some a =>
    simp only [join] at h
    cases hb : Nat.beq (Nat.land (resolve a x).p (resolve a x).q) 0
    · rw [hb] at h; simp only [cond_false, Option.some.injEq] at h; subst h; exact taut_sat g
    · rw [hb] at h; simp only [cond_true, Option.some.injEq] at h; subst h
      exact resolve_sound (ha a rfl) hx

theorem inner_ok {g : Table} (hprem : ∀ code, Sat (value g) (premise code)) :
    ∀ f t s, St.ok g t → St.ok g (inner f t s) := by
  intro f
  induction f with
  | zero => intro t s h; exact h
  | succ f ih =>
    intro t s ht
    obtain ⟨hdb, hacc, hlast⟩ := ht
    rw [inner]
    cases Nat.beq s 1
    · simp only [cond_false]
      generalize rdv 8 s 0 0 = r
      obtain ⟨v, s'⟩ := r
      dsimp only
      cases Nat.beq v 0
      · cases Nat.beq v 1
        · exact ih _ _ ⟨hdb, join_sat hacc (get_sat t.db _ hdb), hlast⟩
        · have hc := ofClause_sat _ (hprem (Nat.land s' 268435455))
          exact ih _ _ ⟨set_good hc _ _ _ hdb, join_sat hacc hc, hlast⟩
      · cases ha : t.acc with
        | none => exact ih _ _ ⟨hdb, hacc, hlast⟩
        | some c =>
          exact ih _ _ ⟨set_good (hacc c ha) _ _ _ hdb, (fun _ h => by cases h), hacc c ha⟩
    · exact ⟨hdb, hacc, hlast⟩

theorem outer_ok {g : Table} (hprem : ∀ code, Sat (value g) (premise code)) (blk : Nat → Nat)
    (NB F : Nat) : ∀ f j t, St.ok g t → St.ok g (outer blk NB F f j t) := by
  intro f
  induction f with
  | zero => intro j t h; exact h
  | succ f ih =>
    intro j t ht
    rw [outer]
    cases Nat.blt j NB
    · exact ht
    · simp only [cond_true]
      have h' := inner_ok hprem F t (blk j) ht
      cases Nat.beq (inner F t (blk j)).n 0
      · exact ih _ _ h'
      · exact ih _ _ h'

def empty (c : Cl) : Bool := match c with
  | ⟨p, q⟩ => Nat.beq p 0 && Nat.beq q 0

def start : St := ⟨.e, 0, none, taut⟩

theorem refute {g : Table} (hprem : ∀ code, Sat (value g) (premise code)) (blk : Nat → Nat)
    (NB F G : Nat) (h : empty (outer blk NB F G 0 start).last = true) : False := by
  have hs := (outer_ok hprem blk NB F G 0 start ⟨trivial, (fun _ h => by cases h), taut_sat g⟩).2.2
  generalize (outer blk NB F G 0 start).last = r at h hs
  obtain ⟨p, q⟩ := r
  simp only [empty, Bool.and_eq_true] at h
  have hp : p = 0 := Nat.eq_of_beq_eq_true h.1
  have hq : q = 0 := Nat.eq_of_beq_eq_true h.2
  subst hp hq
  obtain ⟨i, hi | hi⟩ := hs <;> simp at hi


private def certificate : Nat → Nat
  | 0 => 0x10a1edcb74904023aa195241006db7654904007b00edcb1040000005f04000013c1001db2df68ac100e874a21b04013812f0e98768040070edcb40904012b00987460400e7129009876604006afdcba49040082900000009f042c00121edc9849040063dcba1090400ee00765210400b205432180400f6db9ea8b0400f7ec9fa8b0406772e9d241017cbda86a0400f200987520404c0372d4c1011dcbea8b0400a209532180400e6cb9ea8b0400e4cb9ed8b04007c07532180400ed0cb87680400e2639872a0400f72fa9ec1001d000001bc1002b001d90841001e0025d8d81002e15261ca81002d803661c01001a8318c8601002bae7fb628100198210c860100190290c8601001a83b65da01002a80261c88101e09321080400a2b9eca8a04068260c86010028802a61c0100280261d4e0101c009764604048214c8601001e4032a61c1001e0261d020100c0c3210804007d0ba876804020250c8601001b002e615c1001b99661ce810000001fc10b32108040068c9dba8a04007000a8760040064c9eba8a04006c06300987620407772e6124101e00c98570406a9d90ca41001903b21da01018dc9ea8b0405c0261d581014c98da4b040703b61da0101a44261d8a0100bb9fec8a0405b2f61da8100b739872a04022632e9281003cb9da8b0401470042000c900000007c1283261da010080b9876804018261d92010040a98768040000000f06e761da81
  | 1 => 0x4ab40361d80100aac0321d8810018fee9d024100787b72d5241005a2197292c1008e03fa5da01006ec0372d9c1006e772e8c241009d14e61ca81011fa8421904016dea8740904027726e098763804026c0987318040269c98d43b0402dd06882c10058e1ce90ac10069f72e90a4100513f00a87470400c8f4029d9041004f0000023c1008f00261cd81005f72cf50ac10098402e1d881005e72df50ac1004c76a1d0641005d772e90e41005cf72e95241008b727b6e281003e1d96e92c1008cc8a83661da010089f26350ac10048802a5d5c1008b4890261d8201003e802619181003f7ea1d0a41005872db692c1007f0261c8601003dea1ff52c1006b8391518c8681003cf6a1c8641003c6a1d08241006c036e5da01002ec032ea401007b82e99661d281004bf72e88241007a8261d0a01002d3b5d95241004a772e1d241002c0025950c1002fc03ea1cc10048f72e99241005d025cc8601002d0026194810029b197692c1006e00261d081003e7b72e1241002c6a1d0ca410029003b661c1005981d0c8601005b032e5da01002a402a1cdc1001d8019505c10069590dd0ac1003a772e1524100286a1d08641001b436ea5601004d810c84201004d1da8c8681001a001950dc1001de1d690ac1004b8014c8481005d77260ca4100181952e8ec1001bf6a1d0a4101ca8654390406ad97692c1001a6a1d50e410019c02a1d5c1002ac0372e8c10127654329040061a8721090403402ea588101da87ed4b040
  | 2 => 0x7b659524100b9832ea160100ca7b72cca4100b88adba7eea28100b80c972f6ea2810068f69fad2c100f9cef8261d8601005efaa10824100a9a196e92c100db818c8420100ed772615241005dfa9d08641005d7b69d024100bcfb72e8e4100aac03aa1cc100bbf2eb50ec1004f5d8e90ac1002de1d7b52c1009cbf259524100b9f2e350ec1009ffaa1cca4100ea4e80261d9601009ab6a595241004fc029d09c1004f7fae9d24100992596e92c100dd80261cc8100df43fa1da01008f995328ec1009b6a1cc424100db80261c981004bee9d08641004a7ea10824100bf8010c8401008c9976e9281008c195260ec1001c7725d5241008b2197b52c100bf03ee5da01008a1972e1281009f772d0864100d843721da0100197f69d52410039c021d8c41009d72e369ec1003cf69d0ca41009c7b72e9241008a836ea1601007db6e5952410039ea1084241015975ba4b0401fc098630804032209875280403c7f7ea1d5241007a99721d2810079c32ea5a01007dffaa1d241002eee9d0ca41002a5d8e886c10030b700a75410401be2ef00765410401e800d98600401e609865180400af00a74130402e9c9fdb8a0401e500a87530401be0098656040077637410a040225dcba40904007f842a10b0401aa865cb4b04027206532180401fdcbda76a0401b0098653804026c0c432180401a0654872b04017eea7654904017c654973b04006d2ac00a98470402a9643721b0401ed00edcb30401a5fa87409040069fea7429040
  | 3 => 0x107e4be0b74e407f0a007c06e43900ed8730403b61dc132107413b6a1d241eda743904c00a910a1394f885991ed2fc036a10c100ed8430403b611c10e943f4a20feda980403b6a1816160b96518043b019372dcca4100ba736042e8c8601190b46b4261d0e0136a07507f657421a042d4c860107fb5ca83a041f41e4027627a46d4b71383a326c00a843304d00a743704010c84813b933500a73270769cc42410043216055261ce81da7210904010c4081654721b042550420100fb89a82c91ac5a1a3b0ea843290401b83a6374268da875490469d0a42d94c6010b9653804ae44a76a1d02413340ba9638054dd08681ea842190596610a81639842a042d9486010e8521740b0403e037a47716014b836a1cca410ee729da8120942e2cc003ec8e4ef44f772e5ce412bc439473064cafed7a0401d0c8012b0da84329072e75dac10fb96580403ee5881659843a0403ee59810fb653804046f36c46b23233b3b20f04250fecb68051883fb2e60146700da8770769d952410723e80fca76807729d064150261d0601dca8749043fb2a201b9fca8a043f2a1a010fca8380729fb52c1125da8654906a0f50ac1dcb9749046a025d08601653742b07b508424105321080400bb00a765304037bdcb86490401f9dca7429040320377dcb65490402fe00865430402fc65cba4a04032c225d9eba8a04043500d87620401edeba74290403f800763210402fe098610804036700dcb870402ff872a41b0403b606432180403fb00b764104033f00fdcb10403f633ddcb9839040421c9d876a04012500754370403aa075657321a040335cb7da4b0401ed76a310a040331dcbfe4b0402e9fa872190402b6
  | 4 => 0x4046b5241ef32d43a4394b10fedb78050d03f2dda010fedb98043fb6e20107e0aa0feda68041e3f6a1d2413f712200feda6041a0a12d1b00742108044ab6a1086412ae06d06f3a0087a08f03881cc39949404612734fa1e54300733f312a1282ad1244bd0bd4e50bf096530806e72a1a81537210a043f2e4e0136b93b872a04043c32126d43b52e42a1bf0e32f306d3ed0600ba0b723d4bf0730f3062469621740b043813096521804d0fcb958047104832dfb52c13fb95b743a041891b83e43f4a8801b90b607f0965318041a83ec014c408146b0a51402f82f61b6376460a73d42b0699750ac195ba73a042e994e014660f500fed1cc6c42ea59601468067d87ed4b0419cd9c2e81c02e588601074a96d42b043c4042823a3f746e2ea3f60a422a6829c2b8b80ee92b01a0dc0da12f88883ac9c19513ad19372e552413eb0b952180450a80ee539842a06a5750ac10ba95380400a3098421804194c4201ed8420904c5d0828100ff8b854808bcff4fb0fda8743904dc01e07f8261d46010fcba8804cf84a801d4c8410ba6518048b898299750ec10badb86549043faa1a010fcb86804ee0ccbb50c8241517320a04896b875a041a83f2e5a0100ad45ccef93c8fbc70a7602acca4c9478f69d0424100a742304fd4dc45d4188190194015040810600965108041cc3ec03ea2b04ed00da8730428461d200edc5b10b8fa0ab93ac3fb2d60107d
  | 5 => 0x58a82c14d57d2e5b692c100964320432e50e010964318052fc194decc8c18c184f403fb71601171462063a74310905d0e886c12c19429c1ac25908601b94da2b06d9368ac107e0cb643804d38f539421a04f0c5310807fa884241c5d643a07593a8ac1013dd6d4a813ac1fd49178d960db83fb71e01dc76549043fb70e011e25a70aa0a264d95c0cb653804025908810cb9538072ffb5a8100cb766041bf2ffa9e81009542607fa90ca41095210807597a92c1a865219070f594a81013b54c97bc9c12ed39cec828d2d82943fb6da015a600dcba7043c42893e048c28179c3fb6a2010ad0b20fcb948043e6e76a1a81244c1084029d0cc1124070069a765429053b56b01a826190e017d1e890fcb658069d084241a86421904f9d4f64ed90a81015e12b97a8ae540664ccac28002594c810ab06e00965360462819c8dc56018c2550860173a9084241d87ea4b04057236f0963218048c81aca315420a04258c4201637421a04b8d458037a2e67c89bb69d5241242e9d4a010ba7538044dd4dd08281078eda42090619690ac1008c4dcd6e00361d0c1245cd3901f85583a80369d1c1eda732904ff8f1ba865a43b04afc047722c2cc4b0376e50ca41b95da4b0402550d8100da88a11cd6bfb61d0a41874da2b04d0fed86807b688424129d96886c1a76543905d9690ec12b34a5eda432906197692c1014cc7f8d809d058d3da4ee9ca81169d94ca4113fb9da76a07b69d0a4100a9d2ed19372dd52414f093b752a046fcafc32594e014ea1950a41054210804fc24edd0a811a1eda4219047a0fe32769da814f1eda721904f
  | 6 => 0x4194a230272098521806e1750ac1b95d42b0432e14e01639521a0432d8c601062074b6d853a0418b61790ac106200bb459178ca8c04663b23245a00b80ee3bc624603d84ac8847a82614c6010cb651806db6a168110f945f801d4c8c1853a42b043c83b4517e43300eb19f55e95ed1802c83a0ed86806e13b920f00ff00da871053858bc3c596e90e8100a8733043f6a1a010cba86804036a18810eb4d0d03d216908681d87e43b0426144201fe43209045fc04353a12f30a70770a9369683e470fa1ad0bd0e54e33ab0f45f3087c06e44f0e9439c04346276615690a61ac4e2183903cc3e52a072e01211618e90ac10b62b90b11342350b024a0e53a30cb8658049f12a90aa5ae1ce8100df18f5594bb90c188c2880369d0c10bf0fc0b73a536bda7ed4b07b69d06412b90f23673a7eda410904912d1ec22e0986218044b6e1b50ac10b720ec32ff6a2814c8ab69ff92c11adfe4210906d7618e81d86e42b0405f72e252d2275ec2253aa1690b10cb863804025948813002594981ed865490425884201c3d862a0618a906c101494ae8ff18e57bd984cc01b82e41c94f820bb0ba07107912317f07a07f07e2b00e70e9015ed490ae57b82e14f57f0e9d9818c92aee5f692c124a0096436041f0ab47b87da4b055cb2ffb628116c0780af00ea877047db2ffaa281fea42190404fc2b15736303f3
  | 7 => 0x16e372507b16057e07a0ba0cb963804032e58810cb965804032e59810fec968054e41c4036e9cc106079c62a1a7591a819f693a8ac117315951ccac122800542020425d48201010bd7f44991941bda1faa1d0a41db8742905263b0eb0ed17932a1d50a41a875329046a850fb1635ec1d8e5d06811c1d419404ad4295f71200075423046d05881cc667a097531807aa1d5241744f98d025cc42010e30e57c3d41821ce886c1017c47272b6d875a047c47cd2a36e1cca41ed87329058b82f804a35ed6f03715231d7d54f401d94c412c5c21d690ec1db974290432e9da011ef23306c3c1c9d69086814a8016db6d950e4143a0690cbd804fb0b257b0ee06810bd54d76e5cca415ec438019f13e48cd4cc30b0579659743a043ac03f34a336567a6e34f75612314c5985d08bc66772a827347f2aac98ed4b05498aa2e5f50ec100d4323040350c9c1019d4fb90903950b6da75a050753a42b04025d4d8163d4ffdb87549055891d97e18e5d4a810a70b6321807b61d5241b6d873a0405f93e55b333766c4794fb6b052915a803ac1adb13e1f112952713850598466927a12b47127c7818001cc84810711324ba072d87e42b0404aa5f63e24760e80681261630fe3ec3b263406906a3226ad526db97549059f0036a61c13f60b74adb6a56814e54e90ac10985308042d94dd04281
  | 8 => 0x101b81cccff9580ba962b17775f0064141a76e7a9ec1edb9749053aba9d0ca410b6221073014b02ac23a60fb44053b3f977845f146c07e656e90e812bd228edba429054c656e1ce81728063312b003f572a5376b73498c029cc8c12e02a776d5e6647d4e56873f5ba00a421307b6e88641973ba2b0654ee8ac15343355f86ec1ab4681b22c0210c9c15a5007432704bb656e10e81234cb8da4b0486a82590fc965805284066752c6ff3ea2b632f1a55a05b62314625f2721edba74904f1ce00a4323047a40290c9c153b7325ad1a90c65218076dfa92c12e4c9db76a045019812d4f8dbe802a50cc11e21ba1f2edb954904325946010fdb968042017f0f9a59690ec1edba43904067d4fd3bb26e7341e22fe66f086b8522922000ee9bbd3f0784bf4bfca983b86b06ec9b4294d982e9c860146bda7e42b046b03d02fc3cc06793b76ec72662e52d4f93a51be2fa2fc1fa0ef66b0eb1a91e656d26a7301aa4f12256e90fdb95804e00db987058ec5afb6e1d241a86e42b059bc3bc3b43b8046062e62f5fd4f43b26e71858c52662e62aa2652602e7660cbfedaa056fdbe82e4da4194bc2e9fb52c14784622f32762f55b82f40a4a85d42b04062b67052443c3ae5f90fedc98044f83fb6d6011e113e1e2
  | 9 => 0x5ed833e423a63566b5637330a20b7704ccbb42a01d01f86ec647336336c0e80732af0790e042b01d81ecdbe9ff5cc83c83fb71a015610a06dc3e24f56a57373691f23307f666f7af1a3671258fd0a4827edafed4a044ba5ee90e812fd07007a1b7d43e42b0719750ec15af0c6510805dd0c8e0ca902c101f858f0dd42c407aa7f05397a73ba4ed541ad6bc1d429c02e610c13a201cd5bbdea11cd6d4c99fb1e33f6ad4ab1f71e86650eb7cffd0a874319041e02941d88b401d084c10613b677b06227657d63fd9ea76a07b61c8641c3d962a071761d2810c5430805d0e842c1edba1090658ae86c1872ba1b050d88428196b874a0436590e0101c99f8d191699ecdaedde4bddef4f40fc02f003f6e8c100fdba7046dc2d81e8c9d8f8e94314c86013a6c5d743a04a42e23217b2332a326f17c96ba73a045dc2a08925ae9ca8186ba72a059c9db86a07276a1a8100edb83045a803b6e1c1c5d863a045d806f94372ea7b00cb951804025944813e10cb9528045d46a42a189b1769ce8106032014eec98d485d9690ac1587d0036e54811f40fed958057f806f17ad2e27a80a7065c9fed8a04866a721a40b07f6e9024110e008732304021cc9c101de07b3b61d02411ea26b18400fa51fd6ac01d884410c96218065ae10a81114fa5ae90a81176ebf92c10ee13e01b8c8c0f1e35901e46bd873ba2b071761ce81
  | 10 => 0x690ac42c101e89f9c183a667061d1df1e8400000fc15fa401c4edc0372a18173b00cba82043f72a2013ec0cba4380402e9d04176122535191c9d78c18312f3363549eba74090403ae9cc1ba7eb4b04cfc03ae9dc10662336a1b2dca814aceb72109048d59f6e9f90ac1680060b18e5dd13dddc8186676e7734b57b343c2b26ad00b874305ce17b003b72dc11627a972d0cba8280436ea1a01060a818019519773aea2810e353a00dc95206576e0e8187cba4a06572dce81ba42109042f0af036e9da0157e0dc8658051dd8965ce90ac15fe62e7e600a83210402e0c8c112200b73270657290e81343729da01225769ce814b24a43273c03fad0c11fb86cb42a0403fad1c17341fd721b40b044a599002a1c8c101e829cec86c1a73cb2b07b72c864101fbd7f1db8fffb729d241dcaeb4b065729ce81eb42109069ced0ac101cc49a0700dba8204077472f1267e92054003fb6c814003fb6d810ff0feba8804000edba30403b6e9c101f81ca17b52ac3fdf88f2203773f026666167756f73f06b33e202b838c1a0be4bc8300dba43057f82cc38c390ddc9b039839c3ac1f10d807be5eb7264a90609dcf43f5f80cf060e156d3753ee26463f675342b0198bddac4bb4036e91c12b707700edb4304700edb4704a881e4faa19750ac10bb5372b543127801d9b73fb6e810f600fedc60406fe7634a15bf5e37b61f606136d2b0843a42b0717610e8133c33d6a72e306e2a03327f80f70f3
  | 11 => 0x100b7541059f82c1ef81ec1f17c02a94b9fbcae21d2d02c13be2b354d80c0b136f63f27d0dc8538044061e818285f823d0638d1f036e9d60126d0a285cb72a042e82e5bf007e16256230fdba98053e9ebbb21d524187cba5a043fb21a01feba5490403fb2dc101f9dfb15c14c80326180107686cb52a042bd486d02c16f10af07622136d13c76a521a058c0ec329790ac196cba5a065b294e81a53b42b0407e47e307527753d641f01b81c02a02a5bac07e37e26a806394187b5665f4060a10c4bf50add89df819c1a1ea09b15c1aa818620cba838041cd2a94b52a18b47eba421904ccc9d14e819484201541e1894aeba754904a83a752a05d4ad06c10018217bc061d1a8418be53f6717aa5ed42a2f642473b4a44a25275a777706006d718d41ac2b12c4f0d8dc842815ba26e36d4525a437b54df4183e00187267f062f14f5ee9ffdee57addd41835061d1a4af3003724c8193cba2a05098bc9081cdd2811f988d48dc75df49855959fc18370696310670a8257f61b2dd6815a0edcb4190402e90841753b42b054b4183706c5efa72b41b04c801e20f69ca81343fb60e011fc0018685337b077e5e17f5412943fb64e010fed9680428dcb51d91d13e41829579627741f8037218810dc863804cac8fccf802e908c1965da4b07fad08641572369d87eb4b061d72d2c193d872a041829872cb1b04bd7b72c4241
  | 12 => 0x14b586a421a05a8032e18601eb86549040061a1cb51ed8fc3e451213bf6af2ed0722e94e813632785cb42a055f005ab15006a06b060849f432e9ca013511bc6300fdc868044c8c8ddad5e61f2d0a810169dc9cc0681ff7b57e7eba7439043e4006181c941932060e99c418f85e35a1061fd1cdde41a5098beca00ba403043c018f90617470a15e8559e970dc963804e9938e5b21d6815382f04246fa3203afb86e42b05a9d85220fdc95804187295c873a040060e418f96fe5bc57e063c59a99a11b1dc8021d50410dba42805b715e01876063c43725da0162d7f126d0613b976a421a056b99f048cdf4ae89ec18b8875b42b07ae1d5241181965f2e96810cba5280425d48601521a40b040060b9fedc063a0f288949edc8549065b214e8100182b063f418256f063c060a4182a0638d0f9d9093f12e656c6220bc063941b56d02dc02a5d4c186a752a043b818f54ae7302a02776e696c873a04372596010fdc9680418bbdcfeb8a059b2e1790ac12a927e0018237f04418bdc8dba7a07b721d2415aa1f800fedb70407ff6e47fe560060f90c9ce085f60b05ea0b830dd818a2060c188199818eb4a42a426527624a2c2ac38c391c9807fe62f6e30618c18f07f8062d9ff5ee41f99dc2b43b90d01fd7a4cf1cdc2cc03ae90c100eba47043a91afae90ca4100ecba7054ec18390a8
  | 13 => 0x100dcb43046e86edc2c187813f16e065dcc501cd6e80062ede8418a9062f0197c062e819746ed6216f77b9061cc18e306a2f1063e4cc018418002e9d0c1063a36e9d52410fcfba7549043852fc4ecd905a43b6ea601065c86b56b57dc5cc28c192f761064dddfc19211722ff326975cb4b065d7b52c1975db4b05ef003f2d0c117759139400b53270420695b0288062a452aa00196a5f7303b46579371143b72a2012a8ca5d42b07fb6d02410e6108196b000659818f35f30732108044b418a317d1200e4532b40b065b694e81617320a0769790ac15a686a521a040063b0037258810edc968043e049400629002d4c84100b5323065b2d4e8187cb52a041ed9ad40018b2724fedb549049d40762064d5789ab8187c6ac06388183406290b2b2062e80294c8c10608538d3dc19787f14af4e200ba76204ac9db97ca5ee94e812bc7bf2bd73ba42a04029cc8414bd26300ba722050b801d08481133cbafd4b04192cfd4210904023022f01cdc186c5f54a5098652805af1a9878d4dd6804a418a8eba7329044f40060f0186f7340658418696a0061b57c8e641cc1d1289ea16c018ae12007d064a45801e11410d4ca8a0b15f80666aa067070064ec18f24f42662e6203c01b42541a934363e16ba6a453557e4b8062984e44b40061b9ccd7c4183c4a15af0ffdcfba8a041a6e9ff92c132b
  | 14 => 0x10d1957e0ec19d9ee8c1b57b4468344fc6bdba05c85dc18f3168126a73b41b044e84cd3884c8edc0063e9ca818e8063a41960063edcb1981cd8190717b1eb468066d4395607d062d95d819f7060b977f8062c819220a9330064e0dbd843e07b666135681e818f1dcbea4b07b72d0a4106706e00eda47044d04bc4cc21ed13a1b00e41305bf0fb0690018e472663c1331255fe0640601e71291ba5ec685a9ed25b69ce8106c7ad1e56173b512e06e01c9818f4063d418e2066b5c9018b0123066bdcc1fc818ac063f028cca819323692ec0f6090f50e0d12f12701ee418e17237a9063d1c9419e6063b82f8f7419ae2eb07772f062bc5d8190e0edc938058d019321a4061f1498182c3a666c098631805bc46a98dd4868167b7eea281067803b618e01875db4b07fb6d06417c3d831244b386db52a04e9c07a0065984c64f29ca811380018e86f86fa7e2063a418b6062dc192e62e0f70668cb803a9bb3b67ea2c17230628c5a98dca75490500b100ba541041a17b558419e27f900ca96205f88187c063b01ccbe81922339963a42b0509e5b29ce8106362e0fd965cb4b04185018f1bf53fb6d0a411a41bf0f8583f43f0477e1b07780eba76805ce9086810f75a6400062f81923062ad88c7
  | 15 => 0x17ae14ed02805a4666412a0e81c182600fec96040065ec015084011c3b2ea20107cba3d42b058fc495bcfb2ff52c1c85fd4b05c9403fb218101e8c18677b54c0065c819616f6068ade881973066e1e90196d060a01cdeb81dc2e8021d9441064ac02a19441dba6549057ac1a6c36a063e52e019b96e9060dce9c02e9d801067b8186206b26f0edb76804f3b60700edb8680418620edb83805eb4f00ba862060edd4a817a13fd4f60797690ecb768041e5ea32ebb52c1fecba4907fb5042410fec938044067806ae4f2dca81b72d41b0400609c1a34064f1b5281343fd86ba52a0400609419f876f77106695fd418334a863b7fd7f76b9063a4196577b063e55cc1879129065fc18bd412b53a43b6e4e012de8372e906411c506e0b852180529e14a902c1317520a0403c4b0863ba52a040066cc5e64ee14a81852a41b040064d1d98197a6ae5b0068c418aa062f8193a77073263ba42a044943b6d8e012019ae93ba42a040064c01976068f1d890630dc875490419f8065bd6ac1a2c76bcbeda8a043b69da015e46fbecfda8a04073d73b7f1067f91e7fb6952417740cb65280418bffeda40904029d00c10fa4eeb6da52a0432d8860101cd81a307287601fb4724b82fcfedba4907b6fea2c11436e1da01001920732066e5cf0506806632d77a064d86c01960edba329061d6e92c16f433696cba3a059dd19807e2063a9cb019b57b2063f5cb81962067bc18f706299ce14c01836066066dc6b98f839c193c601fc9
  | 16 => 0x1061fc0068b019e67f84320608819a0065f819ee1753fc068911b19881ae3064f31b614e814919018a34a5064ad4e90868116c0019e37f3068a418a906ad81ae57f55018250bd7ff065f4196d067a429d7dc18fd1ad7b9160731156a8d8c18b7065fd8fc1ae0064e46d8d0ecb968041f4f8327b6a2811d0cc036e58813dfd02f9580ba10b0301cac88430ab0019be7f0068904918e81abb064d1fe819780aa1b1639852a040294c9c1068b0590906488187a001a217eb0628419bb06ab819aa7ed7fd875a40b042d1ec018ae065d81964067818d81ab72cedc2c9fd818b8065c819e21693f0067e10bd0886b10901920068a9c98187807a5a1219750a046b0ce432e4860196ba52a0450b5edb654904af8036e1801c6d873a054d108007e30edb96804acee7694a810a8001876734066c0197f067d819b17e07e20f67ec065a81968066e04fcf9819ee436062b90941801858b01aad06390193a5e4063a85e8eac3b42d41883e02c5f0ee96ba43a046953ce5ae14e8196b753a04bcc18b96f9dc96549043b1ca8192a5393a4067b25b2dce810a93f4060062485f50061fdfb419a896ba53a054ca902c11c4060ce5fb6d6810f41ffb50864100197b7b833a7f72281fec8549041d81a6d01ba44e8399a84183b0fb061840067a1ba2d4f50ac1122cb5d42b061ad4868167d0f7761a40b06dcf50ac141100197d6e2
  | 17 => 0x10018e3067e019fe067f4182f060e41b90a8406ba05e1bcc980d3ca805068f47b064a94b1769233066dc19b5068946b10cc1a3b4a3631064dc79c8adfa47987c7fae9024100182d060ac7ac5985067c86b800638019fa067d4182c067ec182a06aec1afc28c27d00cba86041a394620668c1a802618c814a44ac764116c81a68060d019b2066c01a201a742e068d91f98b019321e217532006acdd9bb6e95241edba409051e079c7a47a11b9ee0936d060c113790019f0068ec19f60609c1ab6060948ac9d85c83b721a0106abc3983c81abd063a82a483f27b6ecfdb8a04797f6e9524136b0b2001a370629c182306bf419f1066a419f91a04274260625a0064c59b41aee060b418ef068bd1993f01967065edfd4ff9fbddf43d0bec78d0ed06220f1068c4193706985cf41a270e4062bc20f006056c0ea6079197da0019f006088ff41a262f84e0750f00062d419ef7ff068d418a5060841ab0067c01af10638c19ab060060ac19a90669c19f717e425068b51d59ac1aec065941979067d4ff188c19291b97e5060c42cc5b1cf51c513478448119d185ec42d43f25da010ec97680727faa28106aac7c403fa90c100fea47043083a0bc8d84501fed8062fdc4320659c1a29001a380c6310805b8c2b818a5
  | 18 => 0x41a6406aa41929068c81b2267772c72a062bde06b9d2a8029508c15f306af9cf80372e5c14395fa0c7ccff4a808dc86549040064941aa57b9673065e51de1ae9d681060d04b8032e4c811f72ffaac10619b27aa1a81069c53bd3fc006bcc19207be068ec1a3a068a59b9c8dc8418a6541abe4a106ad819742ec77c2664ee7e4eba7219053f4abcbfc7c88e08da4f21ca810fdc938040068941a7c0ab176965b74b050b4a8419fb753b41b065b2dd681001a20068b41a33063a01a78063e0187e06ba9ac89a17847d8e41ee01aed279099d59a41b2f42c060b035eb3ee0019ff069dc18f3068c5ac5edc596ba75a050a81b2dfeda849057ac193dcbeda9a045106067c818f80a8001a2e063cc19fc06cbc1a3b42c4b9feda74905bbc1b00069c41a2b06ca01a655e7ecfda9a043fb2ce0123b063cecf21ca810a2c87ed4b040068981abf0689c1836069b018bc060e10cda881862066f819b006c8c1a2e1b543c43b0775b5247a95bd0803b258e010c96318043258c2010fc9638041aed06af5df1eb84cc5a90e818f606190398406ac09a5c902120063e03911ac006c8c183337852946dc3d872a040063941af20f91f25e606937f0019fe067e418e4067fc183006afc182e06f234066a10ac738a9102a14aa192c81a3e76a467296e0506ba419e41ea1796f4107c022091ef1f1
  | 19 => 0x1066e43b72a60106c81ae06cc1a18d9db5dac18f007f06ca13ac18d8d41ab606dc418a6965a42b065b29d6811e296ba85a041c9ac4b8c03729cc173b061a94981aae0075213041d0bb53d44a14acba41b53d9d880372dcc1668dcb7219043b6a0601fedb749044dc02e1c8c10edba8806e8b506c106bc802a08441060b426084201001a6406aed1bdbcc0372e4c10e95000628c1b2c064e5fdc1a746a773c73a062fc00c8408167306d06bd92e5162306bb9db81930064a9fb1d0d96538058c98d0b101b2c32327d4695250cc90b9cac21b29d68133700187f064d5fcc1a7006ca01a3e06a06bcdce12d89ec1b2a6a3736062ece62076b5888502ae00193406ad1a8819a85a51018e833a2fe6f742a4a644186413e632484acdc4a893061e01b3906a90adc1aae2e1feb87490767ae1a8100193146300edc96057f8af435a236b3b45ff426068c97c81a7400db932040068dc1a6906ab99fdcaccfd3d0da90f0dad5f4006c80192d7eb068d81a6806ab59edcc1cb818b306c98333967e72a33e4f3369dcbedab04da50e4006bf9fa41aab06d9c1a66064ac1a3406006ba59e5cb9cb18998a018b14ac06bcdefc197f06d88294306c81dc4ebd7e56e81a2d5b84f94ff5bb06cc14a8186506294d995b54ad4810854b54bc852ec9eb86a054acec00061cc1afc7e7
  | 20 => 0x4006ba019ad06b9c1b631b70e206dadaa9bec1a2157317e1c1af5066dc19f566f53e06d85ab002a1c9c1061f01a240716ea0b506c117f1a10019aa066f81ab306b941ae46f8067f869c3b2e4e014b36ee1d5bc2ea18e010eda868059f7b2ff6ac117dc9ed86a0429618f50ac106a884e0006ab1e815c46c1684006c897cd00a0001b2106aa81bb867d77e00183e063a819a006dcc1aa806aec1b2006ae81aa96236ee067d01e59ade8de842d41b3e5210a906606833b064981b36060d1ce81e87a419c1fa4f290a81067b59ad600dca4305430888da8b91e06a818ad5b1b57d062e15f9680b4d68bfb69064111bec032a1c411e91ed865db4b047a80065e8183806be8cd42bc1b386e877b0648171c38419ee00dc8730721f6d2c1fed874907b6d086411e32fe86db75a040063d0be418782fc001b66065cc183106bcc2a01b316e177677466e67006ca58fc5f418f94f40679c6ac54e507017116206395ebd4901b276720618c19eb603b2e1a0193cb82a04596e0b506c11660018b906d88182d06aa81aa9069e0196f0a406cb5af5dc9dc19a99b018f506863a06c941ab74a8dba7219044c54d0bc81f4db8781dad7ec1b22763355b4183e4ff56e4f6e90424156f455c5093c862a0458818ec670061c0bc4bd00062d41b3e060a4196b069d01aeb06a98c981952
  | 21 => 0x112206885d67612806ec5d858d9be95cdeb891fc1e21fb1f6065bd0a089cc83b6bf52c1531740b05bccae59d996e9ca810654a2821a40b041a3163b821a06e1f50ac1cb8d42b041b660019eb070c44801927739068fc88ffb6e824165ba42a05badea61d2e82c1065f8888884006ee81af00679c1b673a245cd59a9ff5eb8ac0187b0fc0648c1ba57e4fa86549059cd9e16d01bfd065a01a3456707d143d4196a0a16295660d791600dcb83047b87f8006bb41aec06bfc60e14fd26806ee4290b881f5b99e92dd484241066841bc8bc8c0006d881bb506bdc19b206ff81afd06bac19e27306655b022c6680f706e81fe1ea4aad9d019645637bf06fe53d99bc1ae4301876063f87c1d804f03b6a160122e0f71ac067db4210904da01b077a196dd2c10bc07f06c9c2846af6e9d02410cba63805df5afd8e9486810e43316e0ba5d42b045bc006ce81af5066e81bf10ef063d9ca01a2e17d06b81eac1b220e50b76bc1a977a7f4dc8740907f69d024106eec79c0064841baa061d419eb06bc81b37066dc1af106fcc1ae063a061ac3b01b75725068ac2c1ee81b6d6a27b8538064f43801f41fd800dc987041bab1657fc6a40b16276b10600e57ad3e759534780a7b36635a413093b652a043b218e011ab7be143b2d8e0100ecb860402e18c812a4001ab9066c0694e0cba75805bd3f6e9d2410f6
  | 22 => 0x41bec7ec5667637b106ea1ed83601830764069d1ee1f85e9858d116896ca72a040068c01c2307a6b3061981a2877e06a9018322f8069d0306dd9716696ca42a0407a237ab5c873a04584006cd01bff06d981a2c063a8584196807677a06a8019940a67e57ec6af063808e97b82d9f98182d0d581f9002e58c8106e8438c1e5fa81835001b6506ea81bfd06d901a2a063a1de0182b0096530044f81be75aa065941cc1a7d0634428df89fa5ab018bd2373f567a060803b2a1a015ee06dc0183e0688019fa0a813366d72e72a319ac5060a8bc01b26069b32faa1a817f83bb3ea1a8165ca42a047001b3e068901a786fa29cb41a66cbeda6a05ec9fd3fb29d241ecfda6a059729ca810ec65380400c18202e61f215fbc0067f41b3706d94e55eb0032e90c1068faa1f50ac17fd2e31efecafd4b05fac0067e41b34067d41b79062dcf947a96fc4b81bb7767125070c01b6352d66d081b6b7fa57a1c006fac19f8067d01b78070941c3e124070bd4b049cecc189d999ec182e7bf2e1062b01a6c108c0f4bf4b400cb952043b7256016e44b06f73c19ac23022f001be8067d41b3d7dd8d9e0182b7bc2be067b419e71e40edb95805c812ed2f52fc9c4197042977f0d298af01a3620006f98193d067bc19f306cb41b7306cec3fc1c2a5270fe
  | 23 => 0x106df8192106f8c1c705776b706eb58a42b5b9818f77b106adc609cc5cb01864470065cc34ff113f5d900070d41a6206df41be2071bc19206285760ac7b06e5061e0182932b177065f81ab6574065cbb72e82414fd081821762763141e436a4528061881bb3001e41a2e06ee81bb0001b7a06efd8941a53b4d813b84f840668c006de41c3106de01c6b068f818fc06ef9b842dc2edbe15c9ac81ba86236b062406e982a01874173065e9eb01ab26207684f57fe73f76063763856506f4bf6a14f80d9621804183e4e106ebdda419d3accf93b04f367aa1a8106680006dd81bbb4276217ac12e13056d001b62068e81bba06dd41c6706d8c1c2d063e01b740a47a86bd061c01821323068c818ee7f406ab81d18808ad0982cc1ba26ab060c530622680b45fc00dba8005fc9cbc38c187373a13439ef81bab066ed4ec80b9182d040634e20fec95805389ef02782d41a7a0b47e74f24b9001b7206edc1b71068dde941aab4236a8060b905fd060e5a06cd53cc4dd3c40070a41a3606dc41b7e0a07a46b9061b1ff4bfc1a2e068a01bba068e01bf016b06fd256ea0e814fc73b060cd8003b2e56010e24fc06aac006ce81c3f063c01b6c068c81f1e801aa67eb73372806ed81a34
  | 24 => 0x53bd9b1d819ac006eb01c64069c4192f071f81ba606fc5efc8067dc187206bcc19e17f547e068950ed1f1f881ca85a506f8dbd0563f0bb0629c183833a064941ae516b1178c19a1454b54e1207b4ff772372520667545c138019b506f841beb66f87ba42a053c81ab2ea7210904006ea41c61064b01ba8071ec1a6e06e8def05067d0186f06bc019be7f247b068890e1bc42ea1960163b3380b70628c1ae100ba87104bb55881ae406db10d19a8193042f33842d47542676d47266233636d08ff11a41b7d062f0f9199803a233936b001b7306fa91081ca10619d0001c3c069a41ba441eddbb0187f060c0cc85f81bb5071c01c2757d11bec19eb5ea0848c197d17462973c53f625070f85b8d9c006dc41c3b06df41a38069a01ba37b66eb6362b26ee17d07098187e060bccc5be819ea5e93c18656ba6f506da82c818fc066901abc0c9652805da41827063cdcd55e41bb706f859950c05901b674280f44343f7001c3906e841a66064915e8d6e9061f01a3e7b462c06eb8c06ec1ae83153a959427ea001ba0070e01a650648decdba0187b068f55e58ac1bad081baf6b9113a5cb818660af06ae430619c1b63071a91c80179070881c3416f0679979400698c1c36
  | 25 => 0x17eb060a41801ca5161062e4dfc1c2d06bec3b2e160106cb83ae1da011c1bfb1eb1418780b4ca7fd4b041c6cebfca8a043fae560101f883ae596010a2071a02dc006abc3fb2a6010608818aa0a2061c47881878072f4006ab4196b06fa01ca0730065857fc1ca25dfec1901a33062b81bff06cbd78442bb77177b0b60ec96580559ae369da8156706aecb8c0070a8196806f941c7d06efc1aaa6a07f806bf9cb418e0064f8185e067e8182e068c018ab06ff143c63265fc6fb0f4061c4dcd9f06e5ce92ec928c071e01e0b3ec0936a12b7679001c7c0659c1aa95bd7f7060067e4182d0f372c064f4dc42b369ff52c1ea7fd4b0558c4895841c327a9da81001be006a941963070941c78728064e4c857ddbd8f7f3701a2b062981bf7067d41829659cc3bc18bb061b0db8bedbfdab04c2b20eda42804037291c1dc421090437a4071bc1bdab43b6e16013e206fe99f99dd48828c182f441ae2017c5599eadea69cf10ac10a10eca768040072e0a067801b7a00feda70403fae9c122e00feda306a1b50ac12a61f27a20617a43e677b001935071a81bb206fdc1ca406eb01a7706fedf95be818ad568009743004d067f0187706fa1cb019e67fa06be0a0e0064a81aea4a3068a9181285f9c1cad5aa181c6b071efb725524156b066e41a6300c9650057983ee9da011727740668c3f71960166852e53357e52c
  | 26 => 0x1113e93f1ff3ed0842412ffedafb4b04006bbc1c29ca7db4b0729f50ac137a4ed4ec06cbc006bb01bf4063b8ed018e80fb4f42fa4ee169cf6cac136ffedb219040072f019a7071a41c23070901cf606ff81ae9073060dc2801a6f063a81c3b068e4186d76c07d6b7133071b41aeb0728c18ff06cf41cbe73a063801cad341f81c3112cdba7329058841b604b37e91f76e64be6be11b0c2c6572e8e814ef2ab0638c18e9001c21074881ae6072fc9817d41bc9e80070801cf206fe81ae506ffcd9802e9d1c14f94fb1251277e56ba070b0a9c4dffb2dd241104c13812a0aa3fb2d02413aa4e1ba7d42b041b234e1001bfb06b83b3eea281227ba7fd4b05ad4e980072c0197b06bc41bf8073a81abd06fdc1c3d072c84a019c182b0740698c18be070bc49dd8018f306290e981ab5065c41b3162f37e11ef8bc41876125068e41cf407380efd6917c432eb7a10e60ea00b8766043cc3d4006aec1cf71ea1242352ea0a4001978072b41bf5070e81bf406ae81bef060a01b2e072bdcac18b1070f9cf418f05ab0650710698018bb070b1dc01a2a060f81b9aa049018a13a3065b843a57218e810e3c95da4b050a177a661a001bf2065d41caa06fb01c3706fc41cfd06addab41c7b061070ec182573a063b56a01881b81a3d062e01c2976d060f01a27060ec1b3906b12106abc196b06cac1cee
  | 27 => 0x1235db874090418e56b76b86ba6e52059467fb63d1a0001b24072901c3e23906980187206de01d3b060e018bd060e418e4001ca306c8c1c3d070f8187106ddc8e07f72761d6811ac07381a8c1c6e074a41a3e12c27bb9da75a048c0cb818ba7f7063845f1acd8e58c727b616810ba85380614f50ac1001d3a06bf41c37066ec1c7d070e01cf0061ac1b7176e063d0f988c81cbb060f53d851a011a981b7d0659daf01b3f069b41a7f1237bb7af074d0de4bb85dc1bad33056133543c2ec361131fed4329041c76678066d8a942e0c86010619558c186b061900070d01c33071e81af806be81b2e066e0186806db9dac18f195ca83a048b81a3506bc53b81afb072cc18f7074c048d78178818253315e406290af5306ddc1a7532d5ab062e41b3b12d1ba62306c84a893a82d8addfecb9d698b98006be01ceb070cc19b6071e01c32061981b6c77b071f0192e066b01afa5e906bc018bf072c81aea3e11620af0ac069f81a686e6063e4187c071a82892cd01f21231bf4f112206d996fd785ff46bc1b70063bc5edbda572e0e810764ee0770d9a53a8ee0182383ba72a041a7232e2e40795a807a06ce03e46dcad01afe4e7001c3006bd41bfd070f4ae13813ac43bd2818ed07944ae8837995cb43a07b6d0ca41001af206fe81c72070e8c2b63761b21af4e34ea
  | 28 => 0x41ae5061b01b3723200a7657055e43b18f020fb7bc7bb001d3006bb41c6606cf5ebc9c81cfb6be0660639d0998e9d953681ca9075901a7967263d2b800c9656056e41aaac6da75a071b6a16817f406799ccdbe818fa7346f66ec6f06f316a2ae2b0001b39072e41889b81ca5075801a750629c1bad23366b220163069a43e4b9588256e90a810f966d072a818f83ed46e6ea0d95218048da16e90a81069e81ca6d9ea85a05ba9bd40067c89a41cf21a66a66b57f206ad8006ccc1cb322d1fa7018a106e9c1a632bf0e4668072b51a41ca3232069dc006cb81c67074941d6b6c9d499c1cf000a8423041934066ddac81cad063bc6b868d5f1fac2663069841bb90e2072ac0075b418703cb5a077b00752110400718c1abe070dc1b2e072b81c68061f01ba23f709dfc1925073c9762b736109c498c1a6a4e90c19b43a6072a9bf0e944d0f946a01dc91b2779065a87a80067ac9881ceb4735206ae7eb06abc006cb01abc070d41d65072b01d724e754fd58a5cd002595041260073a4187906dfcf071f5ea5ab01bad22817d23614d8ffb6e624175ba43a047c18f8f808c9db75a046c87a16b93c41d000729c1c3006c9c1c6123c07395aa01c73074b81a63061d41b7b2f62b02212b61b25750ac11b00c4c09fc4181ca0
  | 29 => 0x4006dac1aff072a41b6f075881a2d073bc1c784018f94387018bd06f8c18df80196607866c7770652a4074b5f2c19706f006bd4a2fe27a0c1da6075b0988196c064b4c8c5a019f5310dc1b1a9c5da57290a81001d6006bf41b6d068ac1c760729c1ba1076062ec196e20bf12063dd0d99a9dd418c2d83e41be106ff4b9818b81ca3616a597ba42a0479c186200fda43056b9be003f691c1432067c025c842013e10739419a50eda968047b0006d9c1a250728418b5065a01aed27c07495ba01c01cb3075b8bec19695a923a675067b4d381ce37275676f7060d8186401f91f8c0071fc1b6506bd41c6e073941d380688c18ef42e65ed81b9989db5b0ae0e427a064192062cc1bb9064f01d29063a81968072dc1c2b06b9c196742d0e553e0608f257b52c1061d0406198316b099e818e3072e819ae0b606cf0006d8c1965064fcbbc1926166001ac1cfa0e613b0b37ef5e206ac839419ac001c6a06f8cbc1fcd9e44e85a0006d801af0071a41d33063a90a4d501a58f5da16062b81bb44cf203b0206b895b41be27f22337277b257b7fa5a1001b3f06cf41d3206bbc1c68067f41a018e942863c76755238c1da705a43ad6841bbd4c9d01cfd062b419606e06fe
  | 30 => 0x41de247e001d6edcb84290400749d7e00073d08b4007492a1fa92c1001cf046c001a674ee001e20641720b04006f901839001d63425001cebc965439040069f995c84281001bbefa7421904006ee3ea10ca41001dad065900077d772610641001d372b1001df30987208040074d018e8001bb3573001d325b6001bb11f4001cb9b65ea4b040077ac1931001cb6069ac186a001cb5066a400779dc98006ea9ef800778a616e92c1001de05f2001dec0f2001deb3bf001ba4dba7429040072f21d6886c1001ba05630019ff0076411040074b41ce9076901d3b06ff5cf01aff060bc20a23b56f9326016f858818818dcf4006b941b77076e01a39067ec1cfb072d41b7b075b818e906fbc84a256e7ec065c9bb42e90860106e981d2a063f81aea2af062e9bb49dc1af617f06a062d01d7727300542120418710a25f92a4070acfd8187b063a41b6b0609945d0828106dc05c418e15e007e074c8336c063801b6c06006bfed42090400659c8945f41a30fd4320904006dd01d67072b81cf407d2a9074c818e206fa018fe43d0687e5065ac1d3806154626e23b150acfae5b290e816a83eb1f62ff067e43c83cc5d85b02066f5cc81ae306bd41825001a3007b5f206da83d44bc3d8d060c0007591be988d8f018fc001cf007952b798073b019f6
  | 31 => 0x50980077f4aa8006dfd95d0c681001e3f3b4001e3ecbda75a04006cf1da94c681001ead06af40077b81930001cb406a800077801b757654219040077911ac0077b8ae80076f01b7106a980072c96b40078c41a31001cb0fda742904006fe81de7a975439040072a210e886c1001e2aedcba1904007789aa000728c1a63001ca2068e80078953a0006d8995d08281001e2207ae40076a41a3b001e2037f001ebc439872a04007ae819bd001da54f6001be757f001c7a2ed001df9edcb209040076b179c0075fee5950e41001dae229001c23770001dab667001d7a167001df0dcbfa7b040071b89b40075d81b2bfa7654904007695ea8006ca195cc4281001b26653720b040078e429cc8601001c340076431040075f3aa1d0e41001c3c843a20b0400759ea5950a41001d77065f40070dc1934001c36067880079d4ea00075cc02ea1181001c36a74db3b040076d372e8ca41001e6edc9842904006bb818ee001d6400b9860040074d81aeb765ca4b040078994c400799c19b8001e65c98da3b040074bc1936001df907099d28c8681001e6037e001d3e7e9001b6e074f1d8c007085788006db10f4006daedd7692c1001d260065413040078e019f1001d352bc001e356aa001d213a7001d77dcba219040077a1df800788418f5001de60cb3218040073e81aaf06688006fc1f880
  | 32 => 0x1001d2263b001db506cf8007bbd6940073fdaf00076cbf69d0e41001ee5098650804007cbb72dd0a41001dac06be400769e10a8c2c1001ee306e80007692a10c8241001ee0872a40b040076e17e0007ab0019508c1001ebc07dd8007aa01ab8001eba07de00073a97b0007bf4ee4007add9ac0075ed2a8007ad01aec001ef907dd80075e3ee9d0a41001ce25a2001eaa5bf001da8d98ea4b040079eceb4007d91960c8681001f627ed001ea3639001f6006bc8007a9c02ea1981001f654b8001ea3a8eda7a040079c01c25765da4b040079b996e1d281001d63276001d62fea7439040079ea1d28cac1001d3e572001d3d060cc0079daa1fe92c1001e75727001e6206fdc19af001e61dc6542904007ad9bb8007ad56d00079b81a2a001e3c064d0007cb51fc007ac4fe0007ac14b80078e1976dd281001e620648c007ab01af5001e343b1001c76062b4007aa772d08241001e30065cc0079801ae8001e3a098641804007a8fb72e8a41001ea17f4001ef306a880078e7ea1cca41001cfb00a643304006ee419b7001eed3e3001e7907ca8007bac197b001cf76fd001cf2da84209040079d01965001dfc65cb74a040073c55c80078aaa1d04241001e296b9001bab7652109040072ed8c5d02c1001e23062ac0073a01961001e21874a20b040077d3a7f6a281001df8
  | 33 => 0x40075981e34001d2700763110400758d94dd06c1001e73060900077b81837001ded728001ea000a7417040079b98c5c82c1001d3a07ab800779c19e0001e7a743a20b040079e01aad001e77064ec0079c8d980074cd94dc86c1001e73fa7432904007a96636d0e81001dbb067d40079b01eec001d2b063e80079a2106882c1001e6a062f8007996a10c4241001d25765a20b040076c41f37001d2207cf00078cc1ae9001daefea7549040079829d2c82c1001cfc07d880078f7a9d04241001f6406e800073e01bbe001f62534001e3806e980078dcde8007dc019fa001f70377001f3d654ba2b04007cee596e12c1001e3007de0007ce01af9001f6806f9c007d9ea1cc8241001f34073a6e9d95241001f63065c8007d881d7406ef800789c1aec001e26ba7410904007cfb2a369ec1001f3d3b6001f2a7b3001cbe06b8c0075ae1d7692c1001ded065b0007cdd6fc0077ee9d2ccac1001f22dc65439040072d594dc42c1001e29063fc007cbdec4007cb98fc007dc92bc007dc5eb0007be41ab0001f29064c40074eb1d7692c1001e20065e4007c941d37064c8007bcd9521cec1001ef10729a9d950641001f217b2001f65cb4da2b04007bf50e00074b999000778418f0001f6006e940077cd0a8007bcc26190a01001ee5965ca4b040074912cc007bcc1af8001f387f4001f37377
  | 34 => 0x43a1d8cf847d81aa6074f87ac2841f2c26507cc02b87a04a41f3a078a08d41b36074881fcd8818b13e226753b07ae82872062b818af3e70048c19af7a0066881ff9074841fa50789c02029cad02ec207ee030a0a801c2982e82acef81f81f37078ec1e2506cccd073fc1f018ae07ab418e207a9c187f062e85e418af061bc18b600ef49881abc2641f218294ac81aa2074e81d2a0b91e45e90a08028bb077c0287207d06d98ca41e3636f069d01a70071bc5460061f81fb4178095856e5fa9da41ce4075e0cd4ad1e8418bd071d01fe506999ea5fe5e89f9400a40b8061f45dc78c1fb307c5e80a1c41fff0a2e81a6f071b81f2726007cac1a683bc1f12b106a841d39077bca9419e800cb86205fa1d9c1ce2075d8cccac9dfc3fae1a01062e81c7107f881a637a67e97f677f0019e2063ac4c05d005e407fec28b60a1b48cda07833c0762e906fa41c6a336068881dff0688418a2137069ac1ebb076fc1881f3f4b906fc8cd419e5067918a043746a333307a9c287f078c41a6f00a8657042063c11d0dd405e233a334231068801d81d01dfd2e70628019ff07ae41dbd601be713507cf4ccc19e34b700b96510419e13716256a033007a901e7e0a1a81c670a1f01be706fa4283c37f336001d69653732b0400759c1caa
  | 35 => 0x509c18ff064841a230a3a43b721601074fc7f03b82c89cc2c4bc9c9dfe41e3906aa41d330b0278063d94a81eeb16f0639828a3424062fd2c9ab5ab9ec403f12260b107cf1a2751f80b90be07d803d43b4b987ec1ab6075b924c3e1dccb128073e0706d98e8c3b6596013f106de65b690e81078d81d300ad07af89d41eb87e807ba17e828a00ec86580418bb062f0fd0fe9eb41cbd4696aa1a386cb43a0549402d0c9c10141f20b30e7141be63eb2e0309c01aea27237f343c88801ab0075a01d38078902ac1f3626f07ce97dc282e0a3a41dfe0a2801f64067901e640698c1aa2281a7e069dc1ca2071f41a7456f62908bec58818fb779063e899c6b800b20e61f13fe268063d818f8522061a57a419f909ea42ada982b5ed87001a73c85d42b0589c50100af0eb2bc2090ee7693e71fc06ab01d64074d07c438c29c1f3226b07cd87b97cc282a0a3941dfa0a1f0706dc01e60379068fc1a7d069f89b41a6e069cc1ee006da42878004210104d9c18b36b3141c7d069bc1a701099019f63fd6a15eb00dba77048d5be81efe067d1ad4fe989018230ec85380400ea2f313a57a7710e95737ea3ec0608400aa0e60e97642663297fd2f213976677017757200a0a90e52b6083
  | 36 => 0x1014405f4b42406de58c028b90a1b41a7c626674060f41aba07bcc1f7d5f806d801c03903254c601072d4552517a078d82941cb7072e028a4076803072e86067ccf8e56e9ca814fc06ab5a8819f97310649019b6064ec1af33bf0688004435231780e107db01eae0eb2f507690fe01a786a167e094bdcc54c4dd00083801f6b064e41bb167e066b8018f3ff62b078c82fc1f6a0a112607aa818e0064841c6727510f8c1e261604b70c706cec28323bf072d032548601075ec1cb500312407aa018be063fc1c6527307e90210f841e24064e01f7407bb028e4079d81fc1ebe070a8f8828300019eb747d0bc41da1004881ea6062f018fd0718c9c423fb0bb3ad068a01a81fb806fd02981a64078881da067e1f3067a8028fe82e83883d8bbc1e336c4121062ec6d45c41fad0dc95380437254601062f41a7e065f81e71073fc19f1060901979074e42d9eec18a97681f9002fcbb18078c074f916e0689c407dc019f0076b8d8c1e707c5d17f03b6a56010ec9538041a7b0023f42290bc2e906ae41d71113d85accecbe06fc1a24272542d01f3f27807d8ce9818c1b7d078ec1aba1c2c90b018f84b417142600fcc8a02ecba01ab8075c034f516a33a2f71be1fa
  | 37 => 0x5cac2069956c4a901d393e1073c81c74071c8007285ff41ca7105ac043e3ea73d639721a041aeb01007ad41ae26ac2ac1712c1b1e53e6680a3c43f01eaf7275651ae101975c6da95a043194c601073b047f907d9c00696d4ec6c199428ee0f91b67686b9081d323ba073ac1c6d071ac007efc1f65254e608681071a5cc6902c1319720a06e769ce810cb931804010607ee43c81f7d062514d06a48d868428ed650c98f828750a4c028e717033b270076bc1bf4062941f210a106aa81ef37a107abcf918998d1e813d81c74069801b6c5611fa6fd06b8c1d6506ae43194c2013e006ba0f8ae5f50ac12746b03ee73f065a400df454c50bd8ec1e620b10ef07fb17881f81ab507bc01c3c3e107db8282007588536e0a4bccbc4ec1dac1f7181a3d69cb8706bec32d8c201079fc074f52f510b49898e41e600a388287606e8990c9530804a06da01aa406b881fa507862062e07bec1c6e24dac292c1cf5bf181da906af4287f06bc4021c84c1008721704021d044107da01ae506ac7f6904241018cc1e3a5ba427072f81ff81c287a0a2a000e66320a2ec1cb858852817d35098f985079e47b9f904ec7801ab77e552d066bd4bc1f3306ac41f3f639821a05a9419fc677670734066e41e6a064f81bb606bd9a8c1aa6
  | 38 => 0x41ee13f507e9c3076bc1eb5067bc1cb5069901bf70ec951804fb419e86646372b10a188fb8046c073081a790678d0c1b6ef07afcfcc1fa507c06e56e1e3270065e1388ff8cd0182412c0bb781c6507edc6ec1f3b07cd41b337e0624065c138dded089cc50855ddc841f6b07dcdbcd2e0007242f7c207e901f2c36e07b901f3a0a4c8007f8c1c50b9971e07fc41e81b15b11a99d828ff12a07ed43b0ae85fcb1cfa1bb419a53f64f26ba07f841e310a2ec1f390a4c41ee30065326041ae106bbc1c7653ba42a041a380a5a0409db08b0ab16e81d615283b500791dc4a855c032d4c6014000750675671bc065f98bcb171001d0199598d901a7207ef41feb06b4280a3ac6ed9c028a70a588afc4901faf07adc40b30a4accb01a3d06fb44981f337b70a0dc1fed07eec1da56b4072981af872f0c1cac06c882065d81bf5065f01aae3e0066881ca40668c1ca30a3d41f2f01dc90fdb8c1ab6001a67065b10f9b881ab5001fba41506807166d0a3d84841fac07ae81ab906bdd8d598c1f305250728c1f2a72c72d0d4841a663352a5074e8f881cf3071d41c7300f0a0c41c0189588d801a6e07f9d1809d59b028f5120075b5ebc1b2507cbc283307ca429276b0072883
  | 39 => 0x1077ac8c41a6c068d8db8287b964ba3b04ec0325906010c9541805082552e8ec12ae068ac31504201068af1765928156000ce41e280a3aa1d2e8ec10a3cc0241e721af1342fc0a5f42860066e88a01a2c1a006cd4e9019bf0a1891a8d941f60239421070907b819e10081a7feda42904182d36efeda329049d88dbfb6e8e41075d1bf41b7b001cbf1bb0021b0002078cc00c20018380b93b636d3f607dec00a70795791ee4776a307aa84dc1fe20f90a3f8cd44ac328bb47d87d45848ec1ca8074b01df4074b91ac207fc01d3a074ad9841ef0074b57e01ca4075e028e41ef0a3074f828b467f07ec81ca5060d800f8476247d41d2b077cc1ca70a60785781ed27a2ec072f93ad3b13b44d81fe116037a6a207aa41d2d1f4074fcaec28fd12a0c9543804ee4293a076c029262391e407c36606fa81c6e072890ac88019795f60a3892dc1fe4141f6406cf01c7d081d6a071d81c7e073c81ce02ff67d7e54e100407d8c4d01fbf2ea1f20760f61f3072951d01be90728419785f50a3847fc1d29077c4010840c10042107044f0dd81d3b2b70a25741e92761e10a4b4fcc18314bb07eb52e428af4be00b9c7bca9c036e1dc112a07f9c1db11a80739802e5d981001d50c81f81c15c07951b99e8ba44b81fb9744420069ec19e56f1
  | 40 => 0x122940f80282a3b506bc0e9c28a46c1b77078909a81e761ae069bc28b43ea101c7406c9c2072a01aec2b80a4a81a790a4d000a0a4efc18ee6c29be06fb01a2b781d6907ebce07a9c282b963ba2b044c9bbc00a1d428f91b61ee0a19419429213bd3b23a40a2841b74267069b028b13e707884ae4cd8282706bb41c2b22400cb860058c028ac2e31e60626fd00dca3307721cca4107a803068e11e5761785fb7fb6e8a4142f069c803b83ad7878828f437f0a1f01b6f077f0ad06981df00a5f83b7252015bc94cb63a065721d281075841fa50a087fb688241069b50a9f9c51ad8f68ac119058c828101c0a0e590a3d589428ed1aa1e21f832a16732f077a4286948b587061896d8fa96d452ac0a1d533d706da109c1c2a077d41f352ad0a295f90eec3b6d9601074f2d9368ec12ba0cb6418050a800a1f4dd01f6f509a1dd85b81bb0073dc29214302a71fd0b842180405940a0cd35ff40287b3240a0d428630a39c1a290a6b81cbf008742704287e3b408dc4994197a16b0a4f81aa338cbc00a0c510a3b57f428e51a21ba32213f2a40a1b4b3c1b603ff874da3b04de81dec4a1079f0a90506ae1eec606fd96bc00a0bc83603c28eb5fb0a38c6806e0c801dbf0a0fc19e306ed01ab3066f06a41a252828e546606a801ab7
  | 41 => 0x41e81f58f4c06823500cb736049433067f400b40a3e828b20b23a30a2981b3a07dd01e6e3f10a7a8c23442a3310a598ddc2a2b4780798828e20a7c026150601854ba3b042941db4076c89dc1fa6060c02b81b81eee854ca3b053984e41cef07100cb94204707fca52e1ce8107cac1bee0645752fb5a043a636063731ba0b04286094cb73a07e9c8424122bedbfa7b040067069008a428a70a73780a4ed1b4fc01f4bed88c29f81310660a7f14fc1cbd626060c819d1d41ab800ff81e360a298298ddc293a7c28e60a1e81b2e07da01e6206b8cf941e428b62ab32c46c076941c6a072a4c073981aec00c9652052f0ffc48ca0fedc480420793ed07ac87a81b637800a507d941e3f0a28c28cdd0293746907df428b34250a0ec28ef5a700a7213042a27d8ea76a04ff41ff5c4d863a0429ac863ba2b041aa606f80fa01efd0cb95480656e1ca81001f828ac0a4c0bb029f3501e7e3e506fe41c5680ff8007d3ba07cf41e370a2aca80c8428e32fa0a4bd18429b906bfcbac8dfb728ca4107ae123e30dc9548041c6a1cfec283157d3480a5a6572dca8163cb72a0474b394dc63a04036595810fed948041a350029274390788c28a3075dc6a773a9da810a5880371948100dc656043715060154cb72a05c86e82c10a08420a4bc1e6f06fa800a4e01bad872ba0b06192e8ec13f72b8001e77069e8292b0a4d400a1a01a0ce428fc42e0759c1df80a1e06e47c41b7f06e842924
  | 42 => 0x10b0061ee1d2e8ac14bd009c09b41bb2063acdc15f41fa62e94bddca43290402e90cc14b126c4772be56c0a9a418f52e1874db2b04a88f855d3fb6c8241a43b21b0690ec82c137a517430a041da9003a0297a0a3d828e64ac0e63b70a298843606ea82926ba72109041fa746707a847f95c01b2223d2e04702b71099ffb6cca412646ed6614210a98418640e20a20b5954ca3b050ec1de723000e8c1e640e21a506b8cbec1eac068881f3a954cb3b061d32cec1077910e08b400a2fc2fcec01e6f0a3cc29734a50a3bc1e028ff0a2cc1fa106d9c1e7b1f806bf0ff828fb0b20a1b41d6b14fc02e0286f0b90ae4ad0a6ac292b079ad187721d0a410a8cc3081ce10739c1a720718c1b6207ed08e01cfe072a02c93d41c3c4b20b32ef3610b40b506af82d81abf069fc00a2f42dd2ac29710a3e528c1e6d061a0298ad42ec1fb3073cc29d8f02a02cd2c41de13600028bc0bc3ad0a5c1288183c060ecdfc1dff060f400bd0a5bc1d028fb07df41e7706be0fe828f74a10a48cce87d01e3500ca7620428ba0ba3ab0a2b81b620a3a8afcd801db90a7c9523c0edc76805370843b0a1c42925076e90601839073982df1cf68ac107607bd8507a073e15fd3bc4d9c07cd81bf95a00a0e9985006c95db72a043b6552012a50a29003ea1dc1002d8296847a0a3901db5060d13073841faa2c29f2077
  | 43 => 0x152507b8c1e82aac06246618ff91a9f0054302042590c201581da2964ba2b041dab536421a04a004d518429700640a7f94801ebe0750aa9dd32a0a0a01cbd12f312dc484806106dd9a074a494d40a6bc30a5f81d6f0642108049c01cbb0fa008b930739418ab0a5c801310a5b5081aac9c819620a5dc180186f0a2b52ac28f30a6b82b8fd9d1429fb069a81be12f4061c0187407c972ebb4ac12f10a0993850dc7f3fb48424112dcf486c1069bc012d12e0aa0a6a850a5a4c852c01eb7681b6f06e07488254c42010a9fc8a15075dcc8849c282047e072fc296c06295a63b751a048c13e81c2c0a8e4012b0a598fe4aa9a95a90193106ebcb9818db0a5c0e9dc2bf26b064ed9061a029240087423043d828e307a841b828a50a4b41fe9077a51f41efd0a0ec1de8060edf80014840810690a5c82a7b0619c1bb80a7c92ad12fe12307ff11e81c350a5a018a11928828ea22d5823ed515073f400b74318042e10c6012e84360cb751805c004903f82963061f029274770778c1de2061849806b74da2b0432dd0e01075d890a5f029e363b721a0594ee8ac1073d01d76073cc03ed0a3fa5d2e8ac109743180460bffeda21904af8763ba21a065add0e81073b803e7061d818753b9078e41877003e0010c41c1060e41cad061cc1c230f10b90a4d90c6882c14261fa061ba5ae10e8163b841a041ce80028a0
  | 44 => 0x40070e01fa5077e81868101cf90a7b01cf6075005b829aa43d0a5b93a029300a7ad0cc029c80c10c1baf6ea070b81da1539741a041bf2077dc1ea8006e41d20474075c01da4061901fa1001bfa07aeb874290428e972806fc7fb2e8a4100be42a02aba0a68d0d8ac50a12d01c018e606fbda802a314e006fb01dd700c881fc1dc28e20a58029ac0752432f80a70aae5e1330a48029a2007432104ef029af4e5061dc1c429270750c2a2f2c1b8283933b00bd82942ab70a6810cc29643f40690a0901c2507ce0183d0628c1f7a06fd01bb30a8b81da206d2ae00590bd42902ab66d288297f4320a58d1c028fd07306e8419c2a2d63e0684e606c073901bc9acce44f84981da1075b032590e014625fb1be1b906e91afc2af7073a41be8319420a041e7d1a80a0cee4f68ac100953210402fa07706f27f065bc29a406d061f0293846b0a5e90b5612b0a3e0eec1c0af89ac19656b92f306f8dae153ee381b94a82a2807ba13841fc2ab10673340a0c81ce714ed41a899829a812106b3b7101db565b843a044901ce5121316420a041c63001d2f237278073b8013b4670a5d81a82a2452607b901ec2aad0633300a0b81ce31354849c20fd65a076bc18829b53c1d2f2429a4075d482770738848400a5d41a42a23
  | 45 => 0x4d982aa85c03fb6cc11a376cfedba19044e81a70743ba2b05d4ee8ac136100cb75606172dd281061268c8db76a0419680ed953804eca576dd2810c78989800a6a0498033a4390edc658071b6dd2810c64218042a7a3fa0ed6538042e4197073224d501da657efeb5429042ac03ad94012b100ed6560590ed543805e54db72a051a85902ab806de9ede18ae86c1006c41e6c47f075943a55cc282e064b86acbc419e13302bd063b8a701dee065a5cac552a0a5c8aa4631d95cb74a05cc6882c146e0a3c002e1ccc1001e6847b0758429a20a8bd5bc282a2b9155cc2550c6010984318057843ba2b0428254801a956b2e9066e418e6db74329041e63476074f02a690a09419251a22b40a59c286f098543804287a0543108041e89f82acb4a50954308041d73074a8aacb86152e8ac1feda109042a30074d45a59cc9f828b8074a99a02976074ac032d95810cb543804507ff152e1ca810a7a42aa506d9e4f2d8a81b62da1b0400a9981cbb06d8cb0029710a7f81e2553e07fe4895cb64a041ff6643ba2b06572e1281430b84da2b0418b64fd864ba2b04286c062001e31464074a82a370a4d41dae63a0ef0a3d56a98ec5e8b95b874a076e1c824107fbd94e1cac1072c4017232d0aa0a22b20668828ed0a6dcd27e0a6b41a4296b46047e0a5c428018af50c8d2c02c82ae438c2c18ef076bc5b1047162a202a3b4f4101baf07566c073c8207e9c3061a81d26075d800a6b10fc1bf60769176ed
  | 46 => 0x15310726f21a70c96508055e429ac0ab88cd87bcf0b640d3800a7ac1ee74fa072c54bc1c0fe0ad42a210aab85902b7c3380a70a2076b41f828e5b61d2810f50c287c181cdbbd5dc2ae01ed34c3800a7a41ee54f8072bc29ff0aab17b02b7a4e732247f0a0076ac1c780a106fca5b2e12810a29002283e31600e33a73341380a9b4da029a34a4068e01f7f16c16d0b75ea0a7f429e707b8c28a53250aaa93d819a507ac41cad222078ecea81b0fd0ac4185706595e915302d01ce300db871042968ed8fa7b052087a04ac1e0bf828400a281ba832e19201b87da2b042b190e1cac10aa0a1cc32e10e0177b843da2b041e3d6e40be0aad43a83fb19601067c6ed84a04013532928cf41a2d064e81d81ea60a1e8197a0a3c0be8df17a0193b0a5f03b6e12016e000b8423041e387750a106c4ba4fb06e0a4f070720a207195c843a052c4bc82903fc1d7fc84da2b04e912d19d43fa59601b43da2b065bb6d281015b829b62ed067070001df900954320402ef58ef8dc46bdde0e167065e8f3705bd96db74a041d760064321046a031af76a160061943ba2b041df400db11acbe81c38c9db74a0418736210ab0c94218047c040a5f52f42ae10ed9438041e2594db72a045ec017c06ebcaec28ea064004816a8b94c3b42f40a69c28af062edfa76a041f7e327067dc2a2c
  | 47 => 0x49acf882b7e141e792331764fa37a753a21b0419028a5065a01d30174074e01efa319740a045e8ad6e7690e81001fbc3a30778c1cbb0659428a20029e73600aac55bc2c10e109c6902bbc5234a307a981e3a62e0a8ac1f270a92f553a073c418cd102b35070d03e01df112a07af9f95ea5fa01db3ecbfa8b042bff39e8c19a19368ac1060d400a790cf50906842aae62b0a656c0ad4350a8a0bc81f24537073b8a066981802a3e0abac1ef23e84e517a5ac1aedc74329042bb84ff47f07a881e365250a38dd62e301ded1261310f233e06198c981da600cb866041def066941876e3e9ec1061183b828b70ac096c9df81830241ded0c510026523f2273e5077b319368ac1060bc3b190e0177becfdb6a0400c3a888c05630a442c477078b86d41bc28c28800aa901bbf5ab1c197d0b00e8777fda21090418280029fc07be14ac1ce20a8c82abf07b995802850a4b98fe05d57fc1e82bad4f4474078ad3e9312706d602946c90565b21d28196cb74a041842c94ecac8eda7a072fb69e8107de418375be2e417f690ca414e3ecfda7a041825bb1d281025bb69281c86da4b05c4ee008c97d02a270aad02610c2013270a7c01eec4ff072d83ec2d90860107ae41b4ebc8a87c829bf076bb25b692c13ba7ab7a90b41236ab5995da4ea600
  | 48 => 0x41935cbed86a042b6c078ade7c02a24216650accc2bf253953f5a51820a0dc1f41fe3061b57b89f01d10881e2746264eac99002a1420151c19902b3253e5a4101f01fe256f5ed0aa809ec1c250afe4637507ca820a9e86bd10a8802b6a074c0056e6630acc42bf013e5a30e446c4b707ae94f59882a3f32907ae01cee07494fc13d41c680ad876e8842410a3e82b85a41c839c027e6610acbc2bee13c3fd00edc92051b16803851a52d01e6b47356b5e90a9f09ddcd42202a3c073326002bf407c951ac1c200a48d8fc2b2d57f0e007facec82dd086013f25f692c1073a08dc182006888325d4e0166407e8c02e1d1c10ef842ba0b041fb20a5a01f21076941f230729429b8009d89c01bfa36a46c5640a9d54cd3c8f8869019b30700acfc19274e5081d36179065b97bc28ab4eb073900275369066c82a2e6380ac982a6e4ac66c2f026f0af944cc1e630c5cc207ab41cfa3e5077cc2b367f107ba402740c1df426e0a2a41d3c065b02965079e01dfa135078a04d0494ae84cc02732726360ac902a6c0097432041df217626c4a9079808d05dc4953ecded4d849c1981cb31237ee105f4ae05009c54b8283c4ed3bd0648829ba5740b5464067e58cc1fe46a307ec94fd6f42a70
  | 49 => 0x16e11be5f74791c2801e6d068d41ff6068cc2ba00759879819f56428aa52c0a5d800a9bc1c365a40c40adfc1a34068c81ff6001c3557207fd968d9e02b660b0953b01eef0af901e34078b02824102a6e1f50b09c207af42b7e0c1a31068cc1ff5002a6d6770ad953ac1d631e3067c960a5ad4a41ea80a5cc1ea70a29c1f2a117d006760ad913a81f01d97cc296a07ca41ea707a9800af859d42b630b0881e31381e33078dd5bd4b8ff915694e907bb01ea067463e6783aadba4329041e803690cc10759d272406513a06586572e92811c1ded7e706d0a3f01a2d00ec86604047c1c1c2d5b00f1479625336215a94a4fe4286207fb90f8c4b36700acf82bfd5644e407b9c1e7b0eda43804187e07e7644d7bc1e31078b41e2b2b87e407fec80729459d484e136067a8506f068a81d82bfe00ec762047ac99c03b1d9810a7ac1a1f64cba2a0405ab0a366b0ace42bf853f07ac1f06566a06666e074fdd3fc064e460adc41e30063078bc19c02a75aa0eb4735ff33000dc9670558d1d5488fc8283b0a1152b19a42b370afd94f52f41ee0079d0a801c2a07873e34de81e2b16f0789c1e2532a2b207fd41cf00097436041e71071f87e97953e871aa12f07ab5c0678d99c3b61960137a66a074ed93f8
  | 50 => 0x56882bad0ac84014c85812508429aa07ee41faa422062e81f6207e8ca9c2a2c0609c1fe6062d42c81ba600ba91ed3902bf76624b94a60f21f692c122920ec15fc73ff0a6a02b260a2f01eea0ade99012ddaa99d128c20a595807c9428bb0a69c29bd0c067d1ff011dc287f2a20a89daa19c81fa10aaa52d5aa50d94ec2b7757c0680b0d95b95f45c01e6b0b8081ef407a9c04764bf0afc98f52d1aa02b760b708895a9d9c528153428b80f10a6e81e90d55b55ec02e46a70add4343462457a53690842410a2d8fe429a200b8829b707cb028b507af0300b855f828225af0759440aea94e42866071853e01efb6a40adc8298b3f73ee0a6801cba07ad4bb43067fc28b4476e90824162007acc1f3601495ca81d7a0afb0183e06cc01f350ae810bc02be5360a18d5ec1fff5ac6a10adbc2c2e5754f507be029390a0cc1a3a072981ffe20fac1eb20c2c30068f029ff69082415fd07ac01f33012d818732780afa4183b7f807cc82b7d42c00fc81c3b5a9074fd9f82b6c5786e55fb2c293690c824196cba4a0428ac067dc20aa801a35077e01ff9068dc2c2b4b32755ac07dc400ae8418b64fe062896ac1b7307dc01fc1d7306cec067a0ada02ab0070dd5d01ff81f707afc2c290a7882
  | 51 => 0x16e20a5f41f3d5370ab8c55a807bb81fbb073cc2b710b1c0fe465ee073c82ab127c0a20c1ee107a881caa07cb900f20afa46b01ea507dc81eb464b872a041e7a0a8e01ea707aa94801eb407ab01eab012bd2e584ed67654f6e0007432304ae42a3e0a5e81f3a06d0a2c81dc1c42c81a419404ad4334b7593ad9d1335af8297907ce4286f72e4a45333f91603f5dc8ea7b041fb6073b97a59c029bc0aaf81ced4f50b0a01ac28b05b10b0801f35281cb807b9c1f65064d0d07abdd4e842c10750aff42939064b880f5106142c02baf62e0a1dc2be30b437e06edc186b0b507ab01b3ae3e9ec10b807fe803ae18810acdcda41ac1a760018be063d41f650a5c804b141ae0fcc4e829730818e00ac0bf0aefc2c02ae90b107aa018670b50acd402f506ec02f01f31475173063801cee0b686c1068e81ea6063cd3fc296f00bcd6a6a194ca410afdc2c290ad8c1fad5e007a8c1c7cdb8ea7b042bba4fc07cfc9c81ea307cf81eab07a981e6c07ab41e6d07ab94e802f04ea0aff52aca06056c208c12dc1b7a070bc2e4185707bf90c01c7014edc29e507d981f3a07fdd09c18bf07fe8e0afd41f3cdc872190435ac06ae82062e41d6b06ea9d8c19720018b5063b01f3c0aad400b406ea018b7062d018eb07cec296800bb08b044e65bf
  | 52 => 0x14f907a0a2fda882c390c28fd065b01cfc5f8073f41eeb46b0adec1f380b1f92a81eac072d01f3309bb02aed0a69d08d6c81f67681eaf07be02c7a0afcc6d81eab07df01ebe42207a941ef607ad59294acc07ad81eb207adc1ebf00ca41f3007be4287807be003280b0dda8018829fd0a79c36ea0828773ef07bdc1ca46ae0b1f000a38028bc0ad881f2f07ba01f3107c9d5f01f640029e50a2fc29fb0a2ed3d42aff3230759829a33ff5f407b9d6b81f6307aad4f42c7647657b07bd16f549c2a01f301b00bd0799028c29a107fa86c81ea007de02be507a841ea807ac41eb2181eb3201ebb07ab800a2e99f53d12d9381f701cf759b9c2ae807f8029a224ff97cc1f622e12c2b24076a42c750c29fa0a7901e6347557a0a6814996ec2be60a7073b56b41d3d201eaa07ddc1ea7072bc1e7e07ac41d3607fa41d7d079ff6ffaa28107abc407ac4607ae41eac012d12f9d4f267b6946e51cafc2a640a6801f600ab981cc28b842f216ac207d077181bc4bc1ac00d2f5c4b34f167a6536e40a5fc1f3f5390ab9475aa07bc01fbd073d42b730b1c8fec85f0073d028b707b8c1cac07cc12073d83d02beb1ae073dc1ea307dd361fa8ac13f9079f01eac00bfd2eda4b14ef6785d1
  | 53 => 0x41f664e707ecd5ac1d3907e9028a807f8c1ebf0b2b5de42c300aee15941b96d8506b8c3f4493b842a041fb407fc61cb686c107db878c0364066c41fb106aa81ebf064bc1ee007cd0006a94192a0a3f81f7e00d89e0b2d13f41f14c42c90d81dac0a3ddae93cd84c2c710abb5256b4b30b1bc29ed457a81d7d07cc7e90842410a7982c320ac902b66439742a043881f30574d87fa4b053c42e590a0107cf01d270098436041eb412b5a100db747041f3bed7fa4b042d82c645b3edbfa4b041f77c9ed76a042b2c075e028ac76ba752109041fa9142c215a765b842a0420ed061bc18b0075e02bf83fe0a8b01ee94b70b5002876061cc1d770afdcff42a2b0629d2dbb3f61a81002af7071b01eacdb7fa4b041a71067a8ac81c8186b7ea3fa0afd004e35216aa0a39c80c20b18429828a112b00cc42c604ec06b07cfc1bc1f428a012a00cc06302ca24eb06a4ff0a05ac0a395aa13844881e03d43e41dc1f3e06e4704f70d7f81d2306ab99f04076d018680afe4207a129019fc2c3c6226a74650a0e429ee07fb81fa50a4881fe7781d210afc01dea06e8004760a1bc2b690d8842c3b46407ff01d2707fb41f79074981fe607e8d5e02a6f017ec1aab06aa4286d002b676f04620a7ac04e60654fa07b083f41cc3d01f3907dc41cab076a17ec1ee9072dc04e5064
  | 54 => 0x10a5bc18ed0ae0a3e42c0037b0b3858c53ac2a700afb028680b3d58e03fb69e0173e5b107ed028ed7ac0b1fd4d42d02cec067b01b82c630c1c7aa42ba1b043a5c84197356b0b2981fe50a00c414062e4e80a9b428eb7aa0a5adba02ca507f901fce074fa1cb6c6c106ad402e840c1fedb10904052f0ae5636ec0a4a57c0390a95adc50700b39936f562a0b1e5ff0613d0e507e884081fb10a2d53901af20686e00a9a41fbe06ae82c3d0a59c19e66e407598a0b2841fe0002c786290b3955897bdbad8c029f0078d1cd54e82b7c43a0a9a01fbd0a1e82966065881d65081af10676bf06ae42c3c06795b8c90b2801fbf002c775614ba066d1cd82c7f7e607ef82bbf0aca419e10a506790193c06ae0052c0ab5600e15ed2a26b400c9766041b0f081f7e07ea81fb75a707eb45a429ed07cc5cc82bab003d8200207ea16941fab6ee07db4013f0b1c988d18429226e5142b76074a829666ff72f0a0a029fc0a7a98ec1d6007ea82cbd4bd6240a9881f39062f81f360a5813b42bbe07c841f20074fc2ce11019383f132e07c941f2707ca4207bfc19280eb064d005770aeac49f6e1c864112a066f41ab1005941d290780028fe4ba0b1d84ed5c82c6e5ff6e15380b0e82b2c0974208050bcb07d982a3d07ec829d6b00361d1c1
  | 55 => 0x106100ed19a94902aa9654d02cfa0b0957ac1fee56f0ee0b4919ac1f7d0a49df991f13e59c5adc2cb906176d5f3078e03072d1c124071902a27070f429334a26a80aa8c1a6a0b3841ffe5330a0802ec1fbd072c1fd8eba7a057b41cb8072e405bb0aa9c2cb776b5f10a79c29a507ff019eb0c19ff281f7c0ad84db02075bc1ffe0add42cbf0ea7220a4eddf400e3072dc293a77c0699dc841d775eb0b2f9c0b800ec02aa50a68d2901deb06da01ca20688d4bc2c7d0b1bc1cac00cb762041f650b1e019ed07d842dc330292c62c72867f1ec07caddc6e1fa92c100eb40371d981dcfeb6a0773fa9e8176a07c9803a80b2b029e8066f5d8c8f02a7e0a5f1d897a02cae0b35294b55ff224067da4f190a8107dc81ff60acdc2a236f83620669c2cb50af2c9078a41fea07ec42c750ae06fbc30afb71b6e92810a490400e981de1077881d6a071e59d81f22dc6ea4b0437194e01621743ba1b05d9721fa92c107dcb67b21a81072981c7d013fcd887f81a360ad070a42e01abe00dba2305d84bd06f13f47997f079400a9cc29714721459459ae3b69e814fc0a6068cc3c01c260b5063b81cfd73f5fa06ae87d806324ec0a9c53858e42ca125cd56ec2b395370b61650ed07ea834fb7f006cd019a20a7a4ab54c02aad07f981a32095d81c251630b2a43b03bc1fe8
  | 56 => 0x156a2d9809942cef6a00777a3629079b82ced0a8a419fe2429ff0a6f41a23201eab11d8c2079ac1ba2068dc1a3c0a0e0489eb02a674e74f022706d9c2a65224268067a48cc3dd8ac1b2833f00fa02b7a568081a3b072ec1a3c07395ae41da71401200ee7aa4e100f98507aa01d290aaf029ba0ade02bf80a8f029707b25ba06c95cdd2942cf4069f41c2e0eefa7532905595b981fef6b6fea7219041da33710738437190e01072d9f01988186f00f882b730b39d5f43f02b2b07388e071c9cbc1ea30a8d42a230aac42ba5081a78072f400f95b5068cc1a3400f802ce567606d57b0fa0b499b8d9f52a17dc29330b4c1fc94c01ffa6770aad41fa97a40b0c41957a4d0a8d41ceb2f152c5740a0a819f9081a32068cd15b43005e80aad0293a2230b391de17f95e83e4a4b3401a2c601fa90adb81f71102cec008754705cb82be77a90b29c1ff90b1f42979078fc32dd4e0106d95cb81afa002ab10a6bc2ce10a0a038c40b1ec2ca5eb87219041da1dceb86a05a8170a4dc07725f8068992b41e3a0c2c66075fde902ca25e406d842be206bd81ff40770a5d01b3506c808dedcb686c1001a680a4d01caa0b2807f41b5106bd4dd003b65710f0fba421905d12507195cf57ac1e365320b4bd4982ce20a0842f1f060
  | 57 => 0x5ea8029c40c17b923b0b2902a7423406dd02aea27527927a3bd36c06dfd5d57a88dc9ed1f89988e019fb00fd5ebd8d41bae0698c1e770a188dc83501eb776f074e16c44c1488af82cfb0abac29e9082bff7a87b8308c02a734fc2330b3e4286423f06dcc9d02a350a9c58dc1a2a067d4dac48c1b34016c04bd9c4c982aea0ac981aab0a7a1eb98d01bad069881e760b3982bb807fbc1b81fbf1265bc0ae901a6707e9c2bac0a6d9d0ab882c19902cbe07db41dbb06ccc8c403f40a181aa96bc4b82b3d164fba432905dec2079d0c8d5c01c284ba07fb42d6d0aba01cfb481fc1f403f25ad12c0acec1eb30aa9ded1cfc1ca24fe66826d3276a87736287b00a99c1d64874cb2b041d3a070992e0c881cec0ab982b2200fc02ae5441f56ac4a87082b39073c01ca06dcf41eb10a98c2a650a8c42abf4be0aecc1aa60b3f41ceb0a0f004fb2b70b3d0d074c41eb066b142bf85b60dad420b2e1cfc1db50b3f0283b01e9d8b58f42cad6b70aa842a5af81a3b0698400b2f82ae20a7802cf27a662c06e941a3a0a0a01981fb70a6a02b7c07dfc20a0e43d02ba40a6b9500a074b93802cf9401b7273d06ca407ad0aeb82a684f1076a02abe0b1e01f7d076c57d803ea5a51244f62b2078942abf
  | 58 => 0x1076d82c2b07ac8cbc1fbe5569560b2e41df27f6078841deb081eb10afac1ef40b09402f5077c0ba41deb7370b0914925761d281077a01e28010a01a9ea82d9f899a02be606fbd79058d4d56a02b2c075881da30a0dc28290abf020a18ddddcec2d360abc0287558a8ce9419c1d6b07ba81e656ef1c05e31620acac1d615a7076882836082d3557b0abb590109c1e625e21610aca81d605a60768428355332ef0680b4b1af42d1f819981eab5a80a1cd40b3882a3c0650b5f41d6907ba0a85a8c1e636ed3380c2afc069802b3809d077b5a0b3c004264255a50abed698282f781c6d6f607e88188ec82cf30779028c1d226a3074ac98c1ff67e8016902d2a6bb5314ec382c2e0a7f9f9cec42cf22626a22653b23b31463a2082ce40b3b8aa41deb2740acf884a5074849d81de324eb800a88c1f7e002d286b90a0f4286a77153f0b4c01fb50a1bcc09f94cc9ca02cec0b38805a152e4fb23f3ae0b3bd9fc988ebcec0037214010fed85804df420b2fc29ff07de800b3a0a8c1de526e0b3d24f618a810d95438041cf93a6076ec0079f420a18c7d403fa06ecc1e7c0a19cddc8641ebc7744ef5b613552767127600a4313040290c5c14e90b3f9abc44e0536210a04be55c42c21
  | 59 => 0x153a010f818200b1e5cb02bfb0699029b52067ab075b01eff00cba76041d3d358d418290cb7218056e5f902db6070998b8dbd9dc2d6906388dc1cc0d00b7203055add8c2b300a2c418656a0066e81bf70a0be18e886c1010e50e1fec2c740dc9c1ebd76f0afc82c7e5790ae881c690a9b851bb0afe8bb1d842b2e0a2bc28250a8b01fed114c5c82c10a0ac2d657a6001eb807fe028745a000d901b7306dd0ca41ee50b3fc04354347f70b1c1c8c1eb90adf82a6a575071942c7a76b0b0d02bee32c0b0c9585d84d90ce018200b3f8ce429be7b73750b69ccf55f828720aca01eb6066bc1fbd36342f066b81b72079d8bec2cf62fa0a2accd9cf4fecba2db690e813f607ce81fbb2f8002c7c071a0ffcca804314326a80b0fc286c0a1e4bfd4f9e819a42d3f0a1f8eb867be6a57f40b1b5c802bef141bf8764101d6007bcc1d3200ba427058a5ff53c402e884c15ad7b8062d82daa36301fc42c6a2aa0b1d15bdea01c3f33e7fa0b3e029b836f0b684cdd5e0286c07ac0cf41b6c2bf010b5fc02c696fc0b0b4ea99941c342ec07ad17f41a3007bbde9d5a8cc4be01fe007acc1ef6010b0286777b0b4e828793a900a4210053f198c2c395382f90a1cc2d637ad5e722507ab41dbd07ef57ec2e599018b4061801eed4307a50b4855a02be36fa
  | 60 => 0x17bc0b4e42a3b6ec63706c842bb973e06fb01b380aa9419340af941bb20a0c4183b0a7e5dd4ec18c8293d0b788ddc2dea3781bc1b0011bc2d380a8e9bad8d81b200aee1cf41beb06cdc2aa40a6bc1a38060e829f80af9019235a50acb8206fb01be90ab982d7c06fb429790b78428e51a00a1c0046e068dd6902b2d0b2fc293b0b7a02d3f07fcdee82d370a8e5ba98d41aff0aeddcf01bea06cd82aa3064c818390a7dc6d06c4046d06ebcda41be97be467011b17d1b84292b0a4a82db207a9c585ce81e6507990293a07ae82b2b6a30a0e8182f0b3f42c655340693630b094283f0a389eb16f03e42d2d4ed0a3818b836e81bc37d5601be0a8fdebc1bae081eed37a06ea41baa36a07bec2d357ee06fa0dd51990b9ef4d9400b4a9ae02d3437a011a9afc1e6307ae1a842c230a0f428e07aa0f74eb7af0a4a41ea50a0e0182d0b3ec2c630a6f4187c0b2bc70cba218046ec1eea074fee90c4241073e1cccdb19fa5d32cac10aaf1cf94d402e880c1739751a20b0400a8bc2d2d874b42b042ca86327eb0b1b19e8287d4418260b3d02c3c2fe0a0c56a02bfc5e2070b419bd67e1b50dae050ac8829220a0d82b320a2e41af97a35b3073b01c42d245e0072d02dbd873db2b058d0dd9cd4de0de400a8b02d2a3707e9fba21090515bd063982dba37301ad02af60a3f828330a2d81869
  | 61 => 0x42da50a2ec047f0b5a02a6a6fb66606cc02be876d0b1f82b260a1ac1f700b1b8186a0a8a06dc2baa0a2dc4c028e90b2a02d70060d5bb82bf4064cc01d4c9c10a1e020b68c28ea1300b1070d81aeb0f706bc04e428680a8fc2b6b0b0b43982830011f51f1dc82d660a9a1be59901b2e0af9818640a1a402614d810b69418a66f40afc419306a00a3e028b40b295bac18670a1ac4f02b2106089ac01ebb63b842a042d3a082cba16506fcc28ec0708c1aa616407bf02979062b428b8002b6f5fa0a0b036d94e016f00aeb8286913b0b1b07dc59004787660b5842a636f463f06ca42be10618c2a210afb428397e406fd01df806ee819b506d802aad064f031ed1b06e70a8cd8cc2dea1b216c0b1c4196d0a3b02b2b0b4e429650b7c828765e91320a1dc2da50ac8c1bf50eda758042e179c58028ed0a3a08a08e8287f2781fd1370abf04e45845890f42c6a0aeb004760b4fc2a616f263d06c9c2bbf76406fc81b3e0aaac1a3d0a6d818610a7fc31b40b1fff690864172b0b5e81bf353c0a38c2de70a2fd9bc69c2da20a3840060fc29fd0b4f423b4142de60b1b4ed804730b4f02a3e6ef63a06c902bbc76106fbc1b3b0aaa16a420a4c804725a80acc42d3b0a8f5bb98e41b230aeedd801bee06ce82aa70a6c81a3b060f429fb0af9c192676e102e9d46010a1a818690a5ec6d428e706fbc28720b78c6880470
  | 62 => 0x41d2b07ae41d61d9eb76a07adfe92c1012e0186e5e47600aeb55fc2d792e50adfdae9cec1fb90addc2a71077e56b07d82c7b397077c02a7306fe81ef3401a3222a077e02cfd060c41ee6074a47c14fc506fd4036dd0c1b73da2b045ec28e00699b2fb69281073e404b417417b068e9bbc5073e004b317373b0b1d9b9cb67f53c077d07c494818230acfae1fe92c10a0a8186806fc3b7ee1a81178068ddbb1086e82c1068e10f2d0a810a6f8182b00cb4360428ff060ad976d0a8153a2f65740b5ba5b6d0a8107ad419280c1a2601a8429ec0a2a428aa012a9cc82c6d1e8137079f07fc28220a5a89012a5cc42c6c0a1e079c1f2a078955c02b7e0a3858a42a3e0a2c82879002ced0b6c5a9c2bf907a84296707b952d02960081f29661060d4306490016e068b56990cae82c1002c760aae81f290829e00b7f5a841ca9012901ebf0aba4183a5ab2fb07b8c28fb7fd6a30a8841e3a002cac56a7390aca018390b1a9bc82061b029be0c1ee21670b6b004a2060e02cab0b29c2d6b6f1061acb770061b41f270d5a5ce02d630a1c45882b27060a1ad90e610a810b5805941dfd0b6a99d81c2907b801ee2067e819fd067ec28b407ffdf84cfc4b800b2a42d696ef76e0afd4186b0a2e018aa6f8082dad6250acb57c42d3f6f70a8d41c380a0c81f2106bb42cbf070a01bbd06fe1fc460e40ac942a3b
  | 63 => 0x1060ec28630aaf82bfc0b7e01ebd0a4dc292907ac43982e317ee5b3063f42d3c13c13a06cf404ea2280a2e41e2b7720b2b41801a4183a13d0add4b302abd281877131082dab5b11670a99da8db067e840a7e4293b013a489ddc42cac7c1a02861078a8a2c2abc0709c187f00a4321057d02ced0a2dc4ec866712f181c7307c8c9a99a028f10a2e018757c28b45af0b3f4293915a859067e0e65cb42a0418630dc65180419f90a9fc1b2407bd01ee495d873a04022c065b41ead078841b2207b8800b4a08ac2a6007ab05801b215aa07b842da495dba4a04bbc04e1081e220c2ab461da42ca41a11ff5c1810061dd7b593c1a3b442d260aca08ccca8bb96a02da2013807f9da02ca359f0a0e0681bd028af0619819a4075902c3f6af0b8d186ac1a7069995a51069a15060f01ee9012fdd9c2bb45a60b6807f42ca255e0a0dd8e81df7078816cc28ae085b01f2907bd41f28068ec04be061d17a9d982bb35a50b5fcbac2ca10a2b47f14744c41df60b6bd9c02ce3077fd6c85f8763d0d9dc8c089a1b2e9281077e81d2d07a981e2007aec1d63105012f028ab061a58edd902bb15a30b5f42c7f077f56c05f018723419ec96cb42a04d060dce6fe067b818380789d5a01dfe064dc1df8
  | 64 => 0x106db41e8287307b841c39337013e88072c81f7b0afbc2a21446302d3f7761418bc6e106ba7729086410b0a82aec0b7f8036908c10a4d02901bfb079e01c36088ac1b6a06b881b7b076cc00b2b86b428004f60a580292e10d062b18882bbd370062882aad0adcc68c4dc1c730fb0a4c804f50cc0b7e9eac18ab0b0f81df5101dbf1610ada0187d6e4141aef075e41f76072b42bea0a4fd9c82be40b9bc1bab6e70b88829610818b70b2e018a1425136013d01df40c187c06bb85819c42e6e6e60b8842cfd06bb028ee06d981dfc17e1a0013cca7a96720afd81e2c079b4292f1018b00b0f01df3dba4219041dbc0aab4183f0ad95b85ca01d760ad9d7802dff082be70a4f01aee0ea0a4f8187e077b418b4016e19842b32072f001de9827b618307ab42ae90b0a43b41eb60b6bc2db9004b5e941fb0077f44c18fc2927013b99b450b7cde9018a45fa0aed4da01f297a70619ded040b3dc1eab0ab9c18b00eb0b6ec187a32b0b9882dad76b32e075c95b84bc398ad0cfd1e829380f20095422051e8dc51d80259098147a07aa8283d0ec077a0cec3b43bd1a404eb4ea0afb81e2466a0799429270b4c1d9c1abd7b107c9818645ed1290a6adee41f706f4082df07a1062842dbc0b2b96c81a82be00a48c293506c902967
  | 65 => 0x4536f942ba1b054c4188c0a1f81ce537c06cc4052c0637e2357cc2b2567c063898e02bf33a6681f6761e062959fc2d35063b818b80aea41ca90a5a01ee91c610a0ae9c29e742d0b5c42e6307eb428bd0f62c1f6f0afbc18a34a90a1f8257907da81ee701f84fcc4d18c42db83af37a00db91fdbd8db4db007bf0afc019f90b2a214ee8ac1067b028271b512d002ba2677067b06f428653b5014981f6175260187f7bc1d09d9d818bc5ed0b4bc18e80ae8c2bf90ecb658041ca20a58429e07f307ea818b73690abf930b8a98c5ef818f00b7b81eed2bb141f633b15293a1658ada0a1d823b007abd3ac19ef3a3071acea0e9c0dbea76a041cabc9db65a041fa30018b761edc25e80b4a818e30adf99c429bc7ef07e982934071f818b33653530b598f0a2d41a7d07de41ca907af003170a5a8b0638830a5b02e2d668061c02013fc1f82a0293b013f82bf30a89552900b58dde8906381b941aed3060b0bc1bb40618429361af0abc42e23062d0407bc031c293a0aa079f8823100ecba3041ae7076e01f79070802d6a06e801b6f0718c186906db018e1008d06b804fb1818bd2521cd0b581ddc30afc02c2c06ec42aee0b8801f7c072cc2233071
  | 66 => 0x10a9b418290bad018770a2f0507bc428f1078f42d33d97ea4b0569f0f65ca810a6a82938972ba1b042c2a07c8400b1dc1ce43780649c92e5014ece062cc976107f8a5f2e92812e106c9039800b890c062c5ca070adb82cf80b4a8186e77506dec18fd7f50a9981c3c06299cc018fe070841fe006c8c05380acb4b182b6d0b484aa82d7d1ded18941802e58c2016eb0c19ef0e3081fbe06c841bff06095cb8186c0a9900536242cff067b829727c42a80b5ec2d2706288196206de01c39014d480b3f832a70b5e9ec5d6e90b3d01d39076e81d3b06095fec2be80a2c42df47313bd0a98a10ae86c1014cc6078cc1881dfd0ae99c882ab20609c1d37014c82b270b8dc50b3c42cfb0b48c2d777ae69b9837250b3e426c296e7e3702ec1d380b7f41b7406edc1c35064f80531102d767ad65b942cf00b3e819e9074dc59005300c2d757ac61b902d210b1e42b230ad942cf90b7e41b2e082dfb07bd8799fd81c6e074d81eb0067a0296c01ff81fb20acf9ff41bab0a7bc052e063918e81f690afd4ea0195f902e3371a6220600b5cc18a73da857d59f90bc2d3707bac2b270638018f00a7a4dc818ba0aeacdadff01cab0a5a890aea4818c0d28dbe8da9ab16dc1ef43b236e33e7ff0b19d6d428ae
  | 67 => 0x5cec1cfb072c049d2a82a2b0628c2f94d4011aa02c310ad94be02d3506388bec28ea061941cb0065a81af82fc0030b4d039c183f0b5c02ca66a70db6518042e610a3d4bd9cfcd882ee807bd01fbe3240aaac28a272b2aa060e819240bb901f21073e14b4193b3e72f9015bc19250620b4b82d68742060942da40b180a94ab4293e0afd028370e5060f43b42d6e0eb0b8e102f8015b8185c0ae8c2d2d0b5dc2d3763524ab0293d22e0afcc39018f47a2060f01ff119cf41a260bb982ee20a9ec29f30b99c29220a5c81c660c2d6107bfc1cf606bd08d5ce819390bf06bd8ec018be95db42a042bf85e80a9f0000c65320403194d81015a5c5c2b7e0b4a042a70bf060dc1fed0a4e018ef6b80afb82d726300b4c86075b41d6f1e6d95ea4b05d9018f50b89c2ae50a7b42e317215e8062e02e41a780afce572d0a810a9d819a00159990b4942d6f62d502b7b0b9ac2b3b3c4062ac18ff06b817981db6070c01c3e6e506ab54e5d0a8100dc966041ebe07984b1e10a680182a060d05dc28e00aed5d8110a9c405630ba916442b780b4882d346f4732062ed9e82060c81fe6341be80adc8183163006e942e42cfa06c06f881c660b6c005627310acdc2e795500addc2d210b5ad8e5d0a8124182f0b5801c290afa002e5d0c11818ac0a5f1abcb9c28b60bae1df8ba01c38
  | 68 => 0x11390f04bc567062d407f173d5394f60b3940542d666b9242b200b7a1ffc1b750b1d028b573e2bd0b9d0dd02d320b1882b7653d3290acf82e6428196c7f20b9b028fb063cc1ce10fdb86804187507db41f6e11c85fbdcec26f1736079fc1e2777e061c8293b01cf0aec2db62b70b9893e81a7d0a9801ca00a7e13cc2ce207ebc2a39ea43209043ec192d067f000b9a02de47fb06dc5ce8ae43d4186d0b5f82c3e076941c3506be4282032396cb83a05cc8ad81b2453b069cc2a3d077bc293707eb02a36fa43209060cae82c10f5015ec2c3a0b6c0ac42c6c0b3901eff063a019230a5f02db84ad0b8b019f80b5d031a9078aded82afa075fc186f0a8e829f2134102cbc141ffc6f80bbd5bb0186e4b20a8cd2c44e92bc0315e9ac02c390b9ac28ff0b4f42daf2b00b1ac60b38c1efe0639c19220a5ec2db74ac0b8ac19f70b5cee90c82411a7078a5ed02b620abe01d7d061b42a383a20a7c0d984c801d0c4813ee0b2e4207fe5bd42ef20a5d9ba48c8186b3794af53a062a007ad0afb1994186a4ae0a8bd2b61cf2cac1061b401c29fe6ab0abc828a70b6e9cc0abc37e272e082e3e0af9818e53ec2ff061a02ab0065b42a34002e330b5ac183e4370050b4d82d6c7ef06d9599c3a418612f90acb9aa41d7907fd1c9c1ff7071c82a3208193e0b8f03f1f891fc1927
  | 69 => 0x418ae07ca10c6c82c10a1b4009b8400660bacd3b1dbc00798d3a1fa419710b0a078c05b207ac86882cfb065d0193e0b19c1e620a1cc2b31dceba7a041faf95dc74a0469dd0f2cac11fd065b429b81a072f060902c6e016b49081de10b38c2c7f0b9bc2b2b0b7cc182a0c1f3f7fb060fd4c958c2a6e0afa42eed061f02e3f3bb06aa81b2707f992f419706a73eb0b9ecffc0062dd1a0b9c05ab0aca42c7d076fc18e81020b5ac2eeb1226e6061e8b982dab152bc05aa742b28076f818e70c2df00609c1b7d063b82b2267f0b9b0186152406a9c1ef307c88e908e0b94196e06590ee1fa8283006c9024b94ba1791210b5902da4073a15c42e741340a7fd2a5fe829b54a806080070cfd0d82ceb07ee005a86c2dee060941b7b67d0b1e8183f32b0b5a95994941ce656f064a018fa0a2ec2de23a20b8e82eef0abf019bb3287fe0b1a0196d061dc2da80c2b6406a082a6816b0a99c4f82cee063f800b59c28700b68400b5a01ce94a343f1630a0b82a6673b0180b2ec2c770b99c2e770b5a4cb1af1accddc3f02b610b19570b4d4187458c67a0ade42b230a2e15802deb7612e00b5fc47fe0a0a4297a0acac2bbb06a882a6507b983070f028272be077ddfdc20a3f81fb40739158c00fb065c02e6e12e074b5fd01ce2468
  | 70 => 0x4186b0829e57a40b28dbe818734f70acec19b0065b1ecc1dae069a93e01b3e7ff069801f3b3c1f35063a80401d578d6f41d60061a82d2c73f762076f5df8ccd3d4ca93d0ef0196b7b206981be41de97b5777062d82aa20a9ec19bb069a034f700f0745e20c2d2b73e761076f045bc0b2cc2ea3061fdc9c19227e93324f43294f30aabc196a7b1068fc2f3c077a01b3c7b4776062d45fdbe02ca10aa842cf30a9e819ba071e290ac82c1079a93d41e321a000c5e0341c82d2973c73f076e81ee01b00ba84fb41876066882da30b5fc196c0b1d4ee4cc13c87b830bcc019687af068f42ba9061dc1b3a7fb3e95a1079a41c760b2bde802c7f6e9060d45ec44f41461c80a59402d6fcc0710b4a1cec1ebf1af0ba80fb0187507d8c19677ae25cf81da9076e41de506ce5fe81bb177307c9c7b42ba83e82019a10b6896802c743b8079a3b7ee9e810bcb81c74061d42cad77e0b1f5b9c1833179dca2109053c4032e8981743db2b061932cac196ed74a04293e016e01a82e7907cf1e9c273706cc82d21734076c81baa07c801dbe76c79bb85d4ec400d6dc1a4407cede98193f07adc2d200b9e0f902ca807cc428380628860b6c1d6ed06199c805063dc28780ace82b367ed07ad01fb50b0b19841ef407c8479c2eaa068cc1975
  | 71 => 0x42a216bb1f0382e283290bad0287406181eb02ee00bac82ebc0658c18e6081fec0aac99d02a6a07ccc1c02aab07416e066801a6f002db17615210af12d06d01d302eb23fe3630adb8412c099c81f2e0ae07fa81fef0aed000a275db01ca10bae5ae02ce1064c018ad2770a7f8b0bd8018a71343aa0c28fc0b8bc29af3200ad8c1a220658018e30adb41fa61ac0bdd07b4415efc9f42f64edba20904283d0a5c42b2a1519800a06dda81c7f0badc90bdc82a77062ac9d42aae062f02ded6b61eb0b2fc192e0054321043150860106289fb5c88186111eec9e42f6036e0a5b81f764ef2fc065c5db84a04282e46206488196207de82976d84ea2b04055607b0bce5d941c7a1018a012d3a30a5c42eb20baa8fd8cec2cba064a418a62700a7ddfc9ac418ec061fc192e078e41f260b007f9c1882b68079b7ae8842413300a5b41fb147236007098894bc08f48f88fed93a8ac10a5c805e64c2cb70b4bc80c20a29c18a3064989b429f4001dd79520870b4b8193273907b942cb60ba982c7a0669cae829a66a50a78029f307bf818b00a799fe1e942ca47b4062c4187472e0ada02b647fb07f8c2c3a07c881f2f1f50698419a3062f1007cd818eb017911076182d2d064c5d801ee40b2d42ea57635be076f850b6f430a2941d61
  | 72 => 0x1079d82be10ab941f660a9f42abe0a3002dc1c818098c90a39828a6062d82a330b8e8cec2ee60bb902eee065d418f8096c5bf819e71bb07cf42ef673b0af811b41ffe0ab90a85a982a7c0a607d942abd0a2001c01c588c2d828a50bb8c2eed07aa019bd0618c28a97c98880a395ef418ea061c42ee5431062e81dc4fc1b225b173a063d03fb596011b90b4a819e50bbc11811d0fa41f600a6a0282143407f856ec1fec0d96318050e82db3063cd5f96cc37250e010a6b2532dca810a6b43650860100d964604006906a0af0baf90a82cee062cc1920062e9b942f6d064f4a907e818b40aaf42a2b063ac2dfc342e62061e41bef065808733061c8197652007610287e07a85ed82eea0baf06cc29b30bb9819bf0a6950e91b8f8c1e6d07ce829a207f9818ed07fed29c29a8070ed7325b87ea2b049c82dad2395ad64cb72a0400ac067062dca842aba063a02ceb15cc02df928186f065cd3f41cc287f0b9f02aa3064e82a280608c3fb5da016e11f60bda418af7fa2a60bdb52dc283c07ea8297b07e8d38c1930065c118429a4435d3a8ac107e9c1fe646f0b7c71b6e128107efcc9c0063191062cc9f42ab6063902df50b1f42ce7064d82a246be1f30ada41a280b8accb040bdb8a8c2f6a0a1901fa70bcd41bc2b310b7a4df5ef81fac0c97518042aad0a9b06c42c320b6d8325cc6010a0c400600c2ce4064cc18b027a
  | 73 => 0x10bbf02861003901f81fca768182abb0afac706d2705828f3066067063a01833067d02aed066f9cac19207ed2bf22f0fea7680428b60a1d02fa5066a029b307eec1ff212f0a3b7176d92810b5c50f12dd3b81ff83600664a74a607efdca019c29bb001f02067c42aea066ec29f00a8f4007b62e0c6481a418e4060bc19330b9a42fa2063f029ef0a6c07e028b30a8f028b70a1c41d290659419a5072d029b90a8d5bdc283d775002eaf065ac2e22524001e42f8406726a401f6e0b3f42dfd0b7ac19a4071b818fa0a7b428b2082a3a06588293e0ad9c2938065a9d8948c00780bd0660c9a4f07db42dfc071b418f90b8a82cb20b7a82e240b3f02902f6a0a3b02e603610be8cec82b665c18f50bdfc1fbc0b7f8207f85d8418ba52e063bc19a4001ddfc82aa15610ab882c67064e970b7ac2867018a41d819099cd07dac18a506c9828ea0b3e819e20a2a818680b7902d2c061d83082f680b0f9ef42896f81cf30fb0a1e028af52c0b7e02be20e607fd41fbc0a4d4590fc829c06280ba063266301f6a0629028a9edca4290419e00619828e80bba02066cc283d07dbc19e907ffc1e770a08018f773d0b2e86f400730b80612642828e70a29c18b70b8eccf02ee70a8d027ab223063e5bfc19e80b2e419ac064ac18f60a73ac73c
  | 74 => 0x42afd27c6383af3a507ef81ab2075f02eab0acac2fb83311e7066b828f9064c42af6018f42a880b3f0a7bc0780b4b82c720b61c1d251428e1068841e630830ade02fb5637426066a41c270a39000ee241dc9e828fd1233bb06188063b0a80b3e83067fc1d82c700b4b050a2fc1d23188098d509019a70709428e20029c77b90750b1bc2d2b1028be0798018290b8e42ce10b7e42e330b30bde42e6f3703e10a6c01981d32455a01ff00ea0b8b400eb0a60740b4a830b8e02ce00b7e02e320b20bde0419ee02e6e36f066982f7f7e3432062d55a9fb41e3f08296d4220bec4f803a42b740650b8b1007fbc00a57e2062d15a5fb019a50730b1b42d29081d200b7dc5063c018741ae0adcc1c223a90a2fc1aac067f400a406494182e063bc2b72002cf50710b49c2ef706788196c07d90286c0a5a02a37067e02e7b0a58818b20bbbdff42af607ed81bb2067bc2066b82b710a2f0182d00282e0ac8c282d0aa80006f2720b495807dd8c2420b3cc28a2071d8b8428270a8d400e50a020b06e2715c28f4063a418340afb1da45060f1b086a42e2c064e01921063882fa70a2e029b51fd0a084287642770196a066a829be0a8e818f70a189de9bf01939072e41d2e53f53e062882df4
  | 75 => 0x10ac8819f3064d5180f9818bc06cacbd01be13b906f8019e00be003e02cc2d37102fc577c4c2842f270bddc2ea1064d028eb0c1f740a1f019a685ba43a042eaa57306f841b350a9e028f47ae1ee002c43d8377a0b9fc2e3d0b4d420bd441fdce02f25063e90f4f8c18b922106ca0f995c8bc55cc1da1067f47b41be00a9b82ab8562003d42779401f82f240b8e080b9f82ea8064c55c42e620a48d5981bbf066f02879062e10f000ae0f40af3df841f5cd82f2346f0b4ccd1828b00a0ec2b210acc0bbdb8d9b0ed02ea70c19f6082e371230b8ec5102bf10b7c42bfd3eb62c0a5b81fa20be0b8c53f42f350f0002b43cc2b82e76377142b200aae027680a0e8c0a2bcbb819fa06280283907c0bc891b9b88ecc2e64066d02aff382bb05650b543a0b8e82e019b60b8882da60040a0e4b0a2b8bb419f9061fc28380b9d4dd82aff0aadc2f210a2842068882e35068982ee24b6002ac2b0c7be0b3f8a07a0bc811b030a2b4bb028386e03b10ba9018bb5700b5c01cf50b0c8dc01eb00818ae0bca019af0a6dc1932075f57f01b2b0a1b43842e2e0bcc800aa63e0ab0f00bbfc90828ac2eb0a0ddafc1e42cfd0b0c51acec02ea32def418ba56f0b5bc1cf436f07abc1825
  | 76 => 0x40194c8c10b6a8976a26e062f819370bf942f300bcf8182a0a2bd2b98a41ef50bce90dc286e0a1bc282f0a0e81c12a401220bd068c819fc0acac80a8c42a7e0818a71c2a3e060fc2eb50a3c5bc02fcf8800bc0bb0b8b82a3c1c1a31067ec182a0b4902b2a0b8c829300818bc47b239738073d400ba1200bb101a30767182e2d0aca4193c0a3cc2ceb0aa842ab016c26b0979c1ef206a882fe26726bb6e40a7c08f54e5da42eb75380bd8d4b028d3d5f002e83fc2e47068bd2a830b488292e142e2c0b4d139dd989a819f90aca02e302fa2376ed064cc2f2c5f90bce818264be063a92b50cd3893a42a3b5fa0a7c81a335fb5610dc5438049b1d9d7f09b53c17f57a53d82f7126e0648c2833002e01a2d0b480292c0dd902b260b8a82e2e0aa8c8d418b85f70bce12a0ba018e80040fc0b7081a2c7630b08419f60b8a418a10aef41a7c7ba0aa902a380aa882ae02f73fb0a3adba8fb02f374a74bb0030b50b60fb068ac2c207ea0bc902b24064dc2e260b3f819f50b8a02e2c7e8462071bc18a00aef01a7b3e87b957a0aa8c2a3706cb42d3e0aafc2a352f60b5e80150c4813f90a4e5ba01cfe068b98a428ff07bc4ee0fa8ee8ff400b30b40f90bca02d384740a251f9860b081df450e0081a29
  | 77 => 0x42b36065e7ae1cca4107aa01f290b08ffae90a4107d801f2907cf82cf8ec873290400ed25a85b064c02d6068182063e67b0729c1870060ac1c7307a9cec018350abdc06a0067d81dbd0ab89dd19e82824003ac767f64192e0b4f9807dd4263c679060a42e723ae6be0060ea67e6019255c192d0dfb82af46bd0b2cf1b61d6810a2d1ff8186c0a4c819e20a3f81837065a0067c6280a3f4186b0aae428b30a3a82cb10039c3a1512d0c4902dbc064a82d3a57f5019b10aaa42e6e6ba0a0c5fb9d89facea9ff11d189c19e8065b828fc0724220020669800c3982e72002065b400e44438c1a390b8e82e360acc81a230b4b0dec18323c80a98df9c29381829f92610a2e819ee0819f04a376f0b6e050a4cc28380101280e3382e350b8e470a989f982b311498028b9067b428270659028fb068e02cf30aaa42ab876f0660b6bc2e6b0bbe030a0f9580e992f958c2831b61d2814ec3754eb0a881db40384983803841a3676d0b8cc50a981f90c0acbc19620a3e42cf10aa9c28b20a1c428720a0c82e370c8f828b7067ac2a250a7d82d290a4d52842dad0a7e54c99a428360c5431805de42d740bc802ebc0a0c82faa0a0e89a40302fc2f82e310acb419600a3dc1a340b3bc30a8f9f882aa50b49c2933
  | 78 => 0x41835081a3c0628c183e079f81eba3e3063bc2b2a066a006b306d1650669818fd7ed0b5c81b3b0c29740b7f02e740b3a0029080c10adc42b2806aa8f852ac2f6b0a79029be0058c1adac418304300608419650ac9c50b3982b6a0b7ebf6e90a410a5ac1f74066a42937075981d6766c0e08806af069065f42eae0be982f6a77e0b4d81820079e42df86a90689419fb06cdc18b50a5c01f280658c301ab81a038280a6f1dcc2b3f0beec29630ac902d73062802ce30b7dc182a074fc2f77063d03079e01d63068901f72060f36e94ca410a5b81961001a23063a82cf706198292d065dc04c4d02dec0c20019029667ab0acec2d3501aa43d510634c19380b5a018e60b6c818ed0b9984c82dea7e306207dfc1930061fc383d11dc430abac20abfddc0ee019ae0b6c02b3e01aa01882cbd0b7c428bf0a5a41877768067b4197306188197c07c8c1eac0ace42c2707b8c00f306176f078901801b7e1c1b7c067f42dae7b50a4bddb81d210abf400f23906a6060138064d418fd0a6c8187c0b59418e30b6bc18ea0b98df2a30adcc2069c42f6f0b0bc2f6507ec4186d074dc2def0b2ec28f40abf02c3b76d7f60a6e0292747f003c4d7da94a88383912e0b79819340b591e07ded1fc61c78050a0d818f20bfe41970066e419f20b08819ea060fc2d743b407c802afb
  | 79 => 0x1061cdafc9b8192b068d42e2e4265829a60aae0a9c2ca20aae42068c419be0a5b01d7b075f018bf0e0dc0060e019b8079c72d3b4ac1ba3d21b056cc017307b6e10e0ec2068ddea1fdc1fb7502b370adace0b3d82e224220adb406e007a1727a7060fc1fb667d07aa818af063ec18b207b982fed066d02bea0acd8017112c6bf0bae818ac068f81df02c1fb50aba14196a82db4060fc30afa5fb02fec00975320418260a9fc2aec0aae42ab10aac82aab076e42d610ac8028f5062b4293f07b8819a9066c800676bd0ab982eb80e0dc2ef80b9d82ae50a9f82ab00ab9c30abfc28b20a2c4036e18810b2bc2e250a3cc18ab0a4f41ee00669c19b00b6ac9f81fba0a5f418f20b0fc00650bbd819e0069d02f6e0e0bc2865001d030abf02d3d0acc1e8420018c2abf0bbd02a7a01ae01c81a2f07eb828320ade020a3bc2ced0acb828fb77f060a1080a881925001c41842ae00addc29ed0bac828b50e0c418a60bbf0293807aec19a2066ac2b2d77e0609cf982e700aafc18200a5e018770ab842c3a063b42d2c07fe8b9c1a75066b820b7e028280a0856ad5ec48818b2763002d2f7fd762066f04840121741bdad41fab065901b84f82d740b7d8b0e0bc2eb02018ff082abe0a7acf902b2b0b3a82d380abdc28ec06290293607ae419a0066a406b406e063f9fb82d7307ea81833182969
  | 80 => 0x1064bc1efa322fba42090419e706bc02b690ab9c2ae6006902b1bc9ee5ffc2e3b0bacc2d270610ada01afc0ab942ae6001edbc468dbc01cea0639c19bf061b8ac838a5062f819f62818e90aef866eb0a6c828334ea0a1d42eb26ae156901c6d0b2981ba90a49d69806f01a2078062f41a6f07885c07f992061bcc242db7191c9ab41abc1429b14e90b8e41deb103096ec2b280ace8acc00796ef0bca829fa5e30ab0a4941bbf071ac297e0a9b49e1ba400780ba9c2f29062ec2ae15b20a7e41d740aa0acac1bbe060dc297d277005fc1d41ddbb53982db40ba982f28061b01aa607bcc1c692b00a48c29ec0acdc2a5fa029ff06ef5785acc297c5b127606389b9c2de02ba0a7cc00762a12ae001d45f41cc294186a0bc9819b90baa01cf10b18838655fe0ba901a73062e818750bcc0aa01eb506dc57fc1c6507bc429ac4e42ae0acd5f98fe818ab4680d6bc4d818e686db43a0405bd067bc28600a0e806e80725bf0619c1fbe0b3f41826069a82fb10a5dc2069c018b707ac81eee0648c19bc001c5b9c2842e300ba80186607ef51a5a901ab3602e660a6a02d7e081fab6c197b0aae82abb0b2904001c019bf0a5b41d7c075f58983838005dc1bdb9418640e0fc1fbb7f2181a3b467142bef0bfc8182d0b6a81836
  | 81 => 0x42b2b098bdfd81dff076a80068a42aad061a82932006d02b01aa1078cc1b81a21063bd338a0bcf42ebb0aca440b4dc3069ec2ee3065bd70aa90bb13d82b3a7fd081a280aab018690a4c4062c5e5077f01da7002e8cf91a029e10ace0187001bfc1942b6107fd42e680a4d818ee0a68019ea1419f30819350b2884e029e05006fd6fe0a807fd01902b600a4d418ed0a5fc19e91019f20b99c1a6b0badc02e9c8410b5c9faccb4382a06aec19f42ee2e34829be0b2802c7c0a3ec20b7b018bd0b7c81a1fe08e57c57845a018f87a9002d8283f07fed0acb8c2b7206c98b942af001bec2957c81a33069f42fe45b20b9901a2f067d01eff07e802c7a07907ee01fa107ed82d70ec874290400b36f91ab07fbc182f7e0202db8068b41875076a82fe20c2d2e0b5f02b3b0a4c018e8068f8297a067902de8067b418b307bf41f7e07dd02c780aea81dc407ed81fb4082e3a0ae942ba30b08c3826062d9f9c1f7f0b5b8007507707df82d6d002c46a5bddef81824060b429650adb41b2143f0b0842aeb0e0902aea7f8eba420904193d0b2adf9029770b5ac192c001fc69c2bc589bd418e207fac1874073b81872063ac38a90678c2eb2073ec18bc142c64060ac18227bc0b6d04069881da6063cc2f660bef818e10af893bc2ff66ef0760739dac81ebf063925f6e9281
  | 82 => 0x10bb80017a72e72d1e0066902b680add56a41965082f730b9dc1aa70bbbc197b6aa5e12cbf5baca006fdcb02dc2b740bda02b67065901a7a0a7b8186e06be419250b2c018ed06ad41abd6a92fe09fb418aa06ecc38a7660002d8196206ba82da133c006f42d5cac28210bdd01aaa078f01dca0bff060629c1dbc0bfd029ba102b6e082d600a58818fa0a6b11067d819ff01ca82d018a6076ec2ff30a6e42b6d069dcb0a58418f90a6ac20a7adf1632fb065801ae80b5fcce807287290b307ffc19f40bd902aea061c8d0b2b02ca8064fc29270b5f9fdcce4383606b9c1a202fa2ef382df8063a42dfe074060902e6a0a1e828735fd7fb17406491ed407277281751ba0b00e20b2069d418a406a9c1e3907407ff8c0629c1f220b1fc206ac018f707bc81ca207cb81963067f0b9429e963806480bac18a50adc838a20608d0dd8ec18e84a506eb98f0180bb85cdfe9f0648c04a906bcc29e8064f9c06001c99c946e02b850bfdc1aa5078dc1c82f6b0b9bc1a7f0bb9c19730b4edb5b90db8d3fc2068b8ba42b3e002b86dc2bdc953f82d3a06bb02f600a8902b6f0e1060802a3706fd576eb0a6d1fdcab818fa6ff0b7e0bc82a2b01c8c2b96dc2d39642f3f0aa98bb829674f80acf01a7b7ff
  | 83 => 0x41b29060fc38680a8ec00e40f4068fc19a70e2b81aa70601f74690b2dcedc00e37390f31eb32706ae01e6a18b069e8282f0b2a0186f060802df81428b30afe41a270bce02bf30a6f4296b068c81e230b7d828360ad882cb81720819280bdf82d24069f81f3f07ef83822220068901902dc18f307fd9fe01fb407fd018f60afa818838660b9e82c630af942be3007a83c9ce028b20afe01a260bcddffc18650b29c182d0a5bc196b16a0b6fc29c30669428e90838650a7b41ec1aa80acac2a290e0841dfb0a7bc1df2061fc00f11e97fe062e02c617760af842ec2be30ae0b9e000b2cc7f41cf77754be4e7001aab0addc18ed06bb828e1075dc1a230a6d41dfd0a1b800ee1e6734181a75062cc5061a9fec2df30818b006a841de506be02ffd0688829b807ce819236f1079c8197a0e1842a620b0f829ef7730aef82e750b2c42be047501ccc3b4795fe82ca2069d02f780bbd1bc02881e71078ac20e1802a610b0f42bbd0aefc2e740a7b8197d0c0061e819780800bb731067fcae82f3072b0aa9c00b87300ba1e2062bc2069c41a2f0bdad89c2ebd067f82f2f0bbb41df80a6d01d3607cd818f7063fc490ec9bb41e6e078a029bf0a7c02ff92b9634077841ab24e606495ca9bc82e790a6dc1be8066e52bd7893894a5dd938c00b91e108bf45
  | 84 => 0x109b9080e1dc2cb70be8d898cc829e907d06b8000ee1f90f11c2ae60aaf838760b2d82fa2068d429ea06b80ce1b3354e91a0060064d9c0a7a000ed1f80f0182ae50aaf438750b2d42fa1068d029e910cd027c306afc00ec0ff1b20ef1f70cccc50e1d06f818b50b2d02fa00ab9988ccbc19b206ac82a267400fe1b10eb1f67640ee102ae5068a038731bd0b8ac2332060fc2a6f062d02ae30aaec2cb30bdfc1a320a79dd53d0bea418a40bab42f250a9d8481c841f74067b5ca81c3407a8429f30e0b4bb4193973e0addc2e37331073802a6a637067a400ed0ea0fd7637621f5062cc30ab882aba0e1c82cb20bdf81a310a7982ae40adf570bab01abc0bc9019b06bf06006bcd4f019230a9d418a40cb6508042ffb007cc3ac6b53382066dc2b7b0aea155bc0bdf01aba066b81a25068bc28f20a788cc029e6065e44d5ea42c7c003a9d803e8d488069942f7b0bbe42981a2e0ac842efb078e01e2a0a79429e30a7902dfd0a0f42f310ada42cbf0ad9c5e470a3c429e1064bc4d029771720b79c20c2c7b46f068903982bf50b99c00f91ac0b79819770e30bcc818e006cb42b6d0a7d040a3c82b320a7d81e22062981e3501cf57c5df47cde982078842b3132706ab0386b0039c2fb9639751a058e610681
  | 85 => 0x112d22521dcc3061a01b6a060e82ce24f90af902be90e0882c7d0e28018bb0b8821d6e8ac107bb01b3d06276c07be83cc1ae30b4b4ed8019dc03ec3e088c6f43e418f00beb1a801a3f06cf0383a0bcb82cfa075ddac419380788826ed33f0679c2bab63e06afc19a836407efcd8c015dc03e888818ef0beac1a3e0bcb41d7667f2f976a0758999c383906bc81aa80bbf41b3b07be034ef082da5064901e380a7dd4980104a48843e43dc19a60aea418bf67e0bb901eac0bea8be02f280a406de42be50ade42b620addd9b42b63067999b98f42fe901db83d48806e83d831280f80bea41a3c0bdb59c59c99f42ee30bbec1b3907bd81eab2f77680658c2f275670b9842af6097f98cc2be466f73433b0a9d019f3632067dc2af573001db421ff0f50f70bea01a3b0bdb19c13f02aed66467c0e0d81aef06a94bd9d9c2efa06ce01ef50bc982f360b6881e650adc54802b210a59decd7f93e93fdcbc19f6003cc3d87f8c0e1ec2aeb0b2ec2ae30be9c1a3b068e829ef0c2069f82ba60a5003c9da83cc7f42063a856e718b0e1e82cba6290aed4280ce8cb959000c2066dc07690f01fb7680db9490e1e02cb86270a0fc2068d01a3d07e0aba81ab60610a8a800ef1fa0f2767
  | 86 => 0x438e206d80197a069a82f7b0b88c1ff7082bf20b29838a92c1b6732506c07c91dd83f42d3706bb4f80013512509077b22d2c187006dc818b10b8e840e3841b3f069a42f7a0b8881ff60b0b13e819a10b3a898818620c2db07750a7fc1e633240a8881d6506bac29a94bf0e2a02ebc0b2942c270b094077a3c287a36a008ac18f82418af0b8e020e2fc1b3d0699c2f36075fd3e01db9065fc2ce8075ad480192d07df4013235de08a8807eb42f29062b82e37061b41b6f060fd3f818f71820699830bddc1b63076a148440a2e82a390bb842dff0b5ac2dad06ba01ff307ad829fc0e2942c290a3e01cfe07df82ca20a699dc838f00b0882eb90b0842c24522004844c5ddc8a4707eb02f28060f81afb062fc2c37066cd1b01a330e29028f706b902aa50b2842ee0067842c210b6b02eb8079bc2c2306cc01b70067c41aef0b080196e06cf01e3f0a7f81d61004804c08a0b7761818ac0b8d418ab101fab0bc9c183d0699030bcf41da6066f02aee075d002e9c9c10e289dbc2a360aa8c2c7f06b842ebe0a68c2bff0b6a82eb60a7e42c210a7f12e41d3f003f9dd07844b892260b3f4287f064ec1a620bdcc4061a41b6b060ec18a10b38c18f30e0f4bf41902d3f07895db82ebd0678c18e30b7ec2da973e17307fbc1e6c2220b0941efc4fb0a6c42db74fc1a10b1f82c200aff80
  | 87 => 0x4187906ea429e40a0b42a21079f02e6f0aeec20b2f038bf53a064dc18418b306df4387b4af0e1c429630a8cd4e42bad0a8ec2ba50acf41e75074267005ace1ca60f58913b7b12630b48029e3079ec28ae061e1fc02d2e142bac0be902962065a8406bd8283606a842e64fea420904386f066b25f2e12810b0e14e407ae309802ba90e49839220b0dc2d7f008fca0c61672120620a98818740b0dc2cfc0a6fc1e770b9a82bb6062881ba40a0a02c3e0b0e41dc2eee0a4f9d88010b0a8c80105401dc00c90a8b400880a8b4010f0b6f400c2f78003342e2d0031800c2fa3003202b64002069c0012b233191d818ef072d8012713a23212a5451280b1801a6e0a894263e0a09029e35740aee19a81af70619c4c19ad9b42ba706a942f397380b48438f406adc1e261a80ac899901f82b2a0acac296e1a900623113977f0b0fc1a6d0bdf82e26081874062b018660c1ba90afd42b7a0adcc2b720131280c1aa36ad0e406da038670af8029730e0f42ba50a7fc2d33004dc8bc248386e061c818640ac881b740afcd5bc1ff80b29c29fe0e2a8192230383c0e19801360c8b9112677c3018715220b3ac18b20618c1b730b8ec5
  | 88 => 0x10020c6c4197800340f17a0030700aaa80094060cc009f242be6001c1118a4c7061141a4b17a102bfc0adf725f68ac11fa060b71b5d0e8107acc05c5e580662480aa98386b064d82aa107b941eb20021782a03bc00327f0b09c00c1c47d001828019270060bbcc0181b82a6a00506d0a5e401561710afb8019b0ade00202ea20094438a30096429b800918f4bf00a22e748e80245a0325d0e010085c1ea8007582a2c0070e2940181ba500506e9401c1b960a7d801c1b556bb006703f40141ac581b940104fc2f6e00313e06ae400889c016c20b2643419d77b240f2590629c2bf90b48418bf
  | _ => 0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem certificate_ok : empty (outer certificate 89 256 89 0 start).last = true := by
  decide +kernel

end CC107Cert

theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2]
  intro h hp h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  refine Classical.byContradiction fun hc => ?_
  refine CC107Cert.refute (g := h) ?_ CC107Cert.certificate 89 256 89 CC107Cert.certificate_ok
  apply CC107Cert.premise_sat (g := h) hp
  · intro r hr
    have v0 : CC107Cert.value h 0 = h 0 1 2 := CC107Cert.value_turn h 0 1 2
    have v105 : CC107Cert.value h 105 = h 1 2 3 := CC107Cert.value_turn h 1 2 3
    have v196 : CC107Cert.value h 196 = h 2 3 4 := CC107Cert.value_turn h 2 3 4
    have v340 : CC107Cert.value h 340 = h 4 5 6 := CC107Cert.value_turn h 4 5 6
    have v361 : CC107Cert.value h 361 = h 4 7 10 := CC107Cert.value_turn h 4 7 10
    have v440 : CC107Cert.value h 440 = h 6 7 8 := CC107Cert.value_turn h 6 7 8
    have v476 : CC107Cert.value h 476 = h 7 8 9 := CC107Cert.value_turn h 7 8 9
    have v510 : CC107Cert.value h 510 = h 8 10 11 := CC107Cert.value_turn h 8 10 11
    have v525 : CC107Cert.value h 525 = h 9 10 11 := CC107Cert.value_turn h 9 10 11
    have v550 : CC107Cert.value h 550 = h 11 12 13 := CC107Cert.value_turn h 11 12 13
    have v556 : CC107Cert.value h 556 = h 12 13 14 := CC107Cert.value_turn h 12 13 14
    have v559 : CC107Cert.value h 559 = h 13 14 15 := CC107Cert.value_turn h 13 14 15
    simp only [CC107Cert.pins, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨(440, true), by simp, v440.trans h0⟩
    · exact ⟨(476, true), by simp, v476.trans h1⟩
    · revert h2
      simp only [CC107Cert.Sat, CC107Cert.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left, v0, v105, v196]
      cases h 0 1 2 <;> cases h 1 2 3 <;> cases h 2 3 4 <;> decide
    · revert h3
      simp only [CC107Cert.Sat, CC107Cert.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left, v550, v556, v559]
      cases h 11 12 13 <;> cases h 12 13 14 <;> cases h 13 14 15 <;> decide
    · revert h4
      simp only [CC107Cert.Sat, CC107Cert.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left, v340, v525]
      cases h 4 5 6 <;> cases h 9 10 11 <;> decide
    · exact ⟨(340, false), by simp, v340.trans h5⟩
    · revert h6
      simp only [CC107Cert.Sat, CC107Cert.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left, v105, v550]
      cases h 1 2 3 <;> cases h 11 12 13 <;> decide
    · exact ⟨(105, true), by simp, v105.trans h7⟩
    · revert h8
      simp only [CC107Cert.Sat, CC107Cert.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left, v510, v361]
      cases h 8 10 11 <;> cases h 4 7 10 <;> decide
    · exact ⟨(510, true), by simp, v510.trans h9⟩
  · intro a b c d e ab bc cd de hx
    exact hc (Or.inl ⟨a, b, c, d, e, ab, bc, cd, de, hx.1, hx.2.1, hx.2.2⟩)
  · intro a b c d e f ab bc cd de ef hx
    exact hc (Or.inr (Or.inl ⟨a, b, c, d, e, f, ab, bc, cd, de, ef, hx.1, hx.2.1, hx.2.2.1, hx.2.2.2⟩))
  · intro a b x y u v ax xy yb au uv vb hx
    exact hc (Or.inr (Or.inr (Or.inl
      ⟨a, b, x, y, u, v, ax, xy, yb, au, uv, vb, hx.1, hx.2.1, hx.2.2.1, hx.2.2.2⟩)))
  · intro a b x u v w ax xb au uv vw wb hx
    exact hc (Or.inr (Or.inr (Or.inr
      ⟨a, b, x, u, v, w, ax, xb, au, uv, vw, wb, hx.1, hx.2.1, hx.2.2.1, hx.2.2.2⟩)))
