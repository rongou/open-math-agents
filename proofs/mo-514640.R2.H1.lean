import OMAReductions.R_mo_514640_R2

/-! The ten queries were posted by Alireza Abdollahi on MathOverflow question 514640.
The finite certificate and its Lean proof are by @joce, Left to Solve desk note 529216. -/

namespace HammingCertificate

open OMA.S_mo_514640

def queries : Fin 10 → Word :=
  ![![4,4,4,2], ![0,3,1,2], ![2,3,4,5], ![2,5,5,0], ![1,5,0,3],
    ![3,2,0,4], ![3,0,2,3], ![0,1,5,5], ![1,2,2,1], ![1,0,1,4]]

def word (i : Fin 1296) : Word :=
  let x := (finProdFinEquiv (m := 216) (n := 6)).symm i
  let y := (finProdFinEquiv (m := 36) (n := 6)).symm x.1
  let z := (finProdFinEquiv (m := 6) (n := 6)).symm y.1
  ![z.1, z.2, y.2, x.2]

lemma word_surjective : Function.Surjective word := by
  intro f
  refine ⟨finProdFinEquiv (finProdFinEquiv (finProdFinEquiv (f 0, f 1), f 2), f 3), ?_⟩
  funext i
  fin_cases i <;> simp [word]

def key (w : Word) : ℕ := ∑ i : Fin 10, hammingDist w (queries i) * 5 ^ i.val

/-- A finite inverse for the 1,296 distance codes. The two integers store eleven-bit
entries. The first chooses a displacement per residue class, and the second stores a
word index in the resulting slot. The equality below verifies all occupied slots. -/
private def decode (k : ℕ) : ℕ :=
  let displacement := (0x20000180a00000a0040701d0b60280280000a008020000040140900604c00c0384c0700b00780207e01405801002018030020040040080001627c1000101c1840d00a0000200100202a02404007020048050090220140100000c0040500401e0080080100014c098250020500a00301c0040400500a054010050020440080700c0080a80401e00c07000008088000030000000580001000009001048034010050040140000d00802c010230160001f8210000000180f00400408801002010038000040340600101a0080480100806004003000000000040060a40180000601c000030000000680000e0040200100e0100180301a0400102402a0840d00a0140200481b0080000100e0240041182e01600000010004004008000000540200a06a0000380100202c020060100880180a028028000010380400180e02e0100a00a0060080080800807c000060060240000900004c03801044008048010140040000b >>> (11 * (k % 257))) % 2048
  (0xde1278000009e400283388b10b81eb4fe000a14c7336f68734b27df41a173101f60008680024e00115815000000001f13940000001b0008285f03153a708002108313c00fbc96da000003460001355c92c54f284002d588aa8c004120006d0000009d40005a31229933dfb8ae3d40002e0000000019e3bf0000017247a744000000627f931a6a497000001f70009fc4319b42c78a37e55c9d1f4f4c7ec264d2000004b01927d04faea3e0814450450001300016e49c00002a78000f6131d043351ac0001a0003916a38159a5ec001af8b2e4c0000039034c0028d6a28fc0a0000000eddf22a4fc001938006b60003d80000033cc095d00086627c96586a71bb8009f255c00000001084a535720a00020b030012802d26837a001e42c9938f10002a28aa011be8005c4000001ae0005ac00247000001312e800136430000000000000000000000020f5187c80050d000000c9931074000a38000000000023e0000000024c89c88d3b317000001613416ec2cd0a800330e9c200b945000022435598e002ac6a64ce4a3f8124f8279644545bb16200b7c428744000003c63218142b534001a800078ccec0000000083800503000060000000000000049e19c23c3d2a0a122c800000000485ab00000071c003dd8632d538800260000820e9674000000b82d400000218000000001cd2e600000000000001e6af10001a406b40000e2c0047e000e9a31c0011d1594a80091eedc21097992000a34d829f4318fb16001409f8cb4854000000008d017e1a2ca7210c0e30000e6df80009c7b8b9c000c600000176b00a10d3a52a855f6c90328d91d0000000000f0000001f7252000f11d0198730000000005c819800000001aa02121e00000216000944000002049ed5dc475520000036f40e000a700033a454000000008b4b4000000fe4002e60bc05d408009a20000000018276c0029f000000000000000007f94403a1a1a4864000002518005d9239ea80095aed8fb2f0000f2c000001c2a9400000000000000008640028500000000000000000905280004f40000000000000000000000000ce1ce3c00010e98d458001421830005f400016000000002802500015d1871aa284000002b308c0036e53cd74000325480000e0208b658c23ca29f60000000088c00243bca75eb3e36aa872ae0c0000000032c000000006fc0015f9a0001fc00065219800000000d4c00000000000688005dc00124c8c7686540007d0000000000060a0010d800958f51ac8000003f8838000000011296d1c04cc0000040c000000000011680000059c000232b300000141057056499c29495bee52363821400022e8ca650001b380087e2440017c0000000000003c7fc18352272c64000000000015c3581a8db1f9aa66b81b46807c8890dcc115800000287cfa844c126d8005ea00201cce434fd8832733ca000000002460000000037c74caf0000000000016c52f02407ce196e811ef8000003787e4aa1d6f49240000000000019400119400148000e34003210012f44c97a1e2f94004a700000000000996890000000000000050e0000021b0000ead68000003a40002b00083600035c919e6000888003aabcde7afd0000016f1e41b6349dc9b73000000000000000000156903080000009f000000000000000000000000000000000000000117000ea40000045e570de2720000008d8002ea00143a460000012992255724095b4b0000000000000013c61af232467c003f20001a92c80e0000d41180057a0004c0005ae0011100052cee23238c892545b89a500000000000000776650000000003a00046ac802a4d37f600000286000001218005b8824808000000000012a1c6001e718f0000000026b001299ebafc0012bc000da0000010fc39000088000000000015e189220000000004e00001a34a04a48000000890e7403aaa00000156800000dc0b2a8f000d84bfc89000ec40000030a000000009a400000116018fe800000001095cb8000011bc610d7714a52310a37ac0004b35f2b6cac004fd9908205487f95c000800007e0c78004751c4000000002c2000fc9c13b8c1d25b695f400039000000cc5e600000117cc7093948908168000004d46c08556a00000387001104000000005f8cb93f000c3400000000c6c6b0003085689da1e21c89cc4201362000004fc1760026eb5e0de000000000010927685982a451a18007610157bce700000170800000002440c02c8580001c000103c00000000001f0b1a000d20004b99c702c00000000001250000003b5f580000079c24800000424cb1da9863cc001ed0000025f8f77ce0013a800000001131254800b0000009ea160000000000000018c0008700000000000000265000a649a01183a00233c406d0b45703868bce3d5a0920001dcc31d72484e84d800000c8c001b900000266bf5000eb8000000000003b43e00000249bbb2c41b8004dc90c0008e800226002544a90009d17b4041baf457f8002eef0400255932684001ab0012f0002009c52f828a5b0000de0501000097dfa4b87c03b000800756f98004665b28c54c000512e3a4180013454c001a707a464003669988ee2e000630001910f205400062a372640015fc4b000dcd5938469a000000907a0de4000008384e0001129e80017f26d000eaa28ac51b800000000000000ef800000000eb0000001b0dc0009b40008c00055e00122af400009e0129100000000009000470001a014a82cc89fe876d8c0012d00000270176102f9204254316f7a5b2214220005aa301d4002388c4732001a63090000000032d34d1ec000af8ee2ad9ec825b0968283b3746000000f036c59c0039f66722c001de2a4cdc00427001354fdbfd0013fc000000013c800236001069220001169b000000320c4c003d90010b4439d4386c3c72cb1a0a00000000000628001414400018e80000000000000000290b79c968a0005e82f000001b10009d2098000080004dc8d4ef82f10cd9bb2364ab9292b75210e8b3461713228a58006d6254ba2d60006780000082216c858007306b40013d09c962382e345c1c4f48003f52007cb2c2a0ea2039a44680017c86198a001f6c769be00000000406000001f373cba4434c13de200554e5000c200000049a0013b8004d40b9990007c70365d9361deda80004b8e91815638856c6658e000884b4c4a3e961c00000000452000a00f500c4f13e8130480014d800000002030000002f03843851c7664ac1677ad824d80000137a0fc9f6893b80caf81453dc0000078e99e7246e000a85e1b964c33a25d0000a46ec0020282000000000818001f1000654001ce4c40003b8fc003214000000000002a0f407e7d8a2c0000023e8f4003307d1300bcb061f00e52b8001e8128000008a6c940044d000554f7000582211bab0c087078d1b7f00097565cf690a0fdc893e0a715e34a33000b49638c713aeb56d800000decec4943526e85d0000000000034f828002760006840011c8007780003cb555b40006680000000180ce611a834001b00000008f00081cf085b8002064bd332565620024d26f42685c000002d2688bc000000799f52329846b1bd0020523d9300001624212e33f00000005c7d908e966ba8a2a8eb0f62933510f5b294547800000000a0ece41c5017ff0a51c00085e0002400014e7158ab9b5811ce261e16e800168000a170cc1f26e000000000007b72cc0000065ecba291cb1ceb19d08ad8f273ddd14d3fa83249000106000000000000019a9714c80a185800560028000000010f00000000000000498780a49b2089000c44000000000000025e8e44b8a1800424000002e516017456000000badcd0630ce2d8531aa5102fd9f23a57c0001b0007491e20ccf15de231a3c8d8f86d66b3b5000e80fac131051299c3fe000dc8001fc0000018a4eb0790a19a500000c2844450 >>> (11 * ((k + displacement) % 2048))) % 2048


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def point (b j : Fin 36) : Fin 1296 := finProdFinEquiv (b, j)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block0 : ∀ j : Fin 36, decode (key (word (point 0 j))) = (point 0 j).val := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block1 : ∀ j : Fin 36, decode (key (word (point 1 j))) = (point 1 j).val := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block2 : ∀ j : Fin 36, decode (key (word (point 2 j))) = (point 2 j).val := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block3 : ∀ j : Fin 36, decode (key (word (point 3 j))) = (point 3 j).val := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block4 : ∀ j : Fin 36, decode (key (word (point 4 j))) = (point 4 j).val := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block5 : ∀ j : Fin 36, decode (key (word (point 5 j))) = (point 5 j).val := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block6 : ∀ j : Fin 36, decode (key (word (point 6 j))) = (point 6 j).val := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block7 : ∀ j : Fin 36, decode (key (word (point 7 j))) = (point 7 j).val := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block8 : ∀ j : Fin 36, decode (key (word (point 8 j))) = (point 8 j).val := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block9 : ∀ j : Fin 36, decode (key (word (point 9 j))) = (point 9 j).val := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block10 : ∀ j : Fin 36, decode (key (word (point 10 j))) = (point 10 j).val := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block11 : ∀ j : Fin 36, decode (key (word (point 11 j))) = (point 11 j).val := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block12 : ∀ j : Fin 36, decode (key (word (point 12 j))) = (point 12 j).val := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block13 : ∀ j : Fin 36, decode (key (word (point 13 j))) = (point 13 j).val := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block14 : ∀ j : Fin 36, decode (key (word (point 14 j))) = (point 14 j).val := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block15 : ∀ j : Fin 36, decode (key (word (point 15 j))) = (point 15 j).val := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block16 : ∀ j : Fin 36, decode (key (word (point 16 j))) = (point 16 j).val := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block17 : ∀ j : Fin 36, decode (key (word (point 17 j))) = (point 17 j).val := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block18 : ∀ j : Fin 36, decode (key (word (point 18 j))) = (point 18 j).val := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block19 : ∀ j : Fin 36, decode (key (word (point 19 j))) = (point 19 j).val := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block20 : ∀ j : Fin 36, decode (key (word (point 20 j))) = (point 20 j).val := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block21 : ∀ j : Fin 36, decode (key (word (point 21 j))) = (point 21 j).val := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block22 : ∀ j : Fin 36, decode (key (word (point 22 j))) = (point 22 j).val := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block23 : ∀ j : Fin 36, decode (key (word (point 23 j))) = (point 23 j).val := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block24 : ∀ j : Fin 36, decode (key (word (point 24 j))) = (point 24 j).val := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block25 : ∀ j : Fin 36, decode (key (word (point 25 j))) = (point 25 j).val := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block26 : ∀ j : Fin 36, decode (key (word (point 26 j))) = (point 26 j).val := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block27 : ∀ j : Fin 36, decode (key (word (point 27 j))) = (point 27 j).val := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block28 : ∀ j : Fin 36, decode (key (word (point 28 j))) = (point 28 j).val := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block29 : ∀ j : Fin 36, decode (key (word (point 29 j))) = (point 29 j).val := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block30 : ∀ j : Fin 36, decode (key (word (point 30 j))) = (point 30 j).val := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block31 : ∀ j : Fin 36, decode (key (word (point 31 j))) = (point 31 j).val := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block32 : ∀ j : Fin 36, decode (key (word (point 32 j))) = (point 32 j).val := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block33 : ∀ j : Fin 36, decode (key (word (point 33 j))) = (point 33 j).val := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block34 : ∀ j : Fin 36, decode (key (word (point 34 j))) = (point 34 j).val := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem block35 : ∀ j : Fin 36, decode (key (word (point 35 j))) = (point 35 j).val := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma decode_key (i : Fin 1296) : decode (key (word i)) = i.val := by
  obtain ⟨⟨b, j⟩, rfl⟩ := (finProdFinEquiv (m := 36) (n := 36)).surjective i
  change decode (key (word (point b j))) = (point b j).val
  fin_cases b
  · exact block0 j
  · exact block1 j
  · exact block2 j
  · exact block3 j
  · exact block4 j
  · exact block5 j
  · exact block6 j
  · exact block7 j
  · exact block8 j
  · exact block9 j
  · exact block10 j
  · exact block11 j
  · exact block12 j
  · exact block13 j
  · exact block14 j
  · exact block15 j
  · exact block16 j
  · exact block17 j
  · exact block18 j
  · exact block19 j
  · exact block20 j
  · exact block21 j
  · exact block22 j
  · exact block23 j
  · exact block24 j
  · exact block25 j
  · exact block26 j
  · exact block27 j
  · exact block28 j
  · exact block29 j
  · exact block30 j
  · exact block31 j
  · exact block32 j
  · exact block33 j
  · exact block34 j
  · exact block35 j

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem keys_nodup : (List.ofFn (fun i => key (word i))).Nodup := by
  apply List.nodup_ofFn.mpr
  intro i j h
  apply Fin.ext
  simpa only [decode_key] using congrArg decode h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem upper : ∃ S : Finset Word, S.card = 10 ∧ Resolves S := by
  classical
  let S := Finset.univ.image queries
  refine ⟨S, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ (by decide +kernel : Function.Injective queries)]
    simp
  · intro x y h
    obtain ⟨i, rfl⟩ := word_surjective x
    obtain ⟨j, rfl⟩ := word_surjective y
    have hk : key (word i) = key (word j) := by
      apply Finset.sum_congr rfl
      intro q _
      have hh := congrFun h ⟨queries q, Finset.mem_image.mpr ⟨q, Finset.mem_univ _, rfl⟩⟩
      change hammingDist (word i) (queries q) = hammingDist (word j) (queries q) at hh
      rw [hh]
    exact congrArg word (List.nodup_ofFn.mp keys_nodup hk)


end HammingCertificate

theorem OMA.solution : OMA.R_mo_514640_R2.H1 := HammingCertificate.upper
