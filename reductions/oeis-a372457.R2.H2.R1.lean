import OMAReductions.R_oeis_a372457_R2

/-! Terminal valuations for A372457. The parent reduction by @ordinarybob supplies the Hensel
lifting and the two-root description; both are used here at new exponents.
Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a372457.R2.lean
-/
namespace OMA.R_oeis_a372457_R2_H2_R1
open OMA.R_oeis_a372457_R2

private theorem rootInfo (p n : ℕ) (member : p ∈ [7,31,37,43]) (pos : 0<n) :
    IsLeast {x : ℕ | p^n ∣ ((x)^2+(x)+1)} (sInf {root : ℕ | (p)^(n) ∣ root^2+root+1}) ∧ (sInf {root : ℕ | (p)^(n) ∣ root^2+root+1}) < p^n := by
  obtain ⟨index,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  have existsRoot : ∃ r < p^(index+1), p^(index+1) ∣ ((r)^2+(r)+1) := by
    have lift {s c : ℕ} (p0 : 0<p) (hs : s<p) (h : p∣((s)^2+(s)+1)) (inv : p∣1+c*(2*s+1)) :
        ∃ r<p^(index+1), p^(index+1) ∣ ((r)^2+(r)+1) := by
      obtain ⟨r,lt,_,hr⟩ := roots_exist p0 hs h inv index
      exact ⟨r,lt,hr⟩
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl|rfl|rfl|rfl
    · exact lift (s:=2) (c:=4) (by decide) (by decide) (by decide) (by decide)
    · exact lift (s:=5) (c:=14) (by decide) (by decide) (by decide) (by decide)
    · exact lift (s:=10) (c:=7) (by decide) (by decide) (by decide) (by decide)
    · exact lift (s:=6) (c:=33) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨r,short,hit⟩ := existsRoot
  have least := isLeast_csInf (show {x : ℕ | p^(index+1) ∣ ((x)^2+(x)+1)}.Nonempty from ⟨r,hit⟩)
  exact ⟨least,(least.2 hit).trans_lt short⟩

private theorem monoRoot {p a b : ℕ} (hp : p ∈ [7,31,37,43]) (pa : 0<a) (le : a≤b) :
    (sInf {root : ℕ | (p)^(a) ∣ root^2+root+1}) ≤ (sInf {root : ℕ | (p)^(b) ∣ root^2+root+1}) := by
  have left := (rootInfo p a hp pa).1
  have right := (rootInfo p b hp (pa.trans_le le)).1
  exact left.2 ((Nat.pow_dvd_pow p le).trans right.1)

private theorem depthBound (p v k h : ℕ) (hk : 0<k)
    (step : 7^k ≤ p^h) (first : 2*7^(k-1) ≤ p^h) :
    2*7^v ≤ p^(h*(v/k+1)) := by
  have tail : v%k ≤ k-1 := by have := Nat.mod_lt v hk; omega
  calc
    2*7^v = (2*7^(v%k))*(7^k)^(v/k) := by rw [←pow_mul,mul_assoc,←pow_add,Nat.mod_add_div]
    _ ≤ p^h * (p^h)^(v/k) :=
      Nat.mul_le_mul ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) tail)).trans first)
        (Nat.pow_le_pow_left step _)
    _ = p^(h*(v/k+1)) := by rw [pow_mul,pow_succ']

/-- At the last exponent dividing the polynomial at a counterexample, the
same integer is already the smaller root at a much earlier depth. -/
private theorem terminal (p n : ℕ) (member : p ∈ [31,37,43]) (hn : 4096<n)
    (bad : (sInf {root : ℕ | (p)^(n) ∣ root^2+root+1}) < (sInf {root : ℕ | (7)^(n) ∣ root^2+root+1})) (depth : ℕ → ℕ)
    (scale : ∀ v, 4096<v → 0<depth v ∧ depth v≤v ∧ 2*7^v ≤ p^(depth v)) :
    ∃ v, n ≤ v ∧ (let r := (sInf {root : ℕ | (p)^(depth v) ∣ root^2+root+1}); padicValNat p (((r)^2+(r)+1)) = v ∧ r < (sInf {root : ℕ | (7)^(v) ∣ root^2+root+1})) := by
  have hp : p.Prime := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl|rfl|rfl <;> decide
  have p3 : 3<p := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    omega
  let : Fact p.Prime := ⟨hp⟩
  have pm : p ∈ [7,31,37,43] := List.mem_cons_of_mem _ member
  let r := (sInf {root : ℕ | (p)^(n) ∣ root^2+root+1})
  let v := padicValNat p (((r)^2+(r)+1))
  have pos : 0<n := by omega
  have hit : p^n ∣ ((r)^2+(r)+1) := (rootInfo p n pm pos).1.1
  have nv : n≤v := (padicValNat_dvd_iff_le (by positivity : ((r)^2+(r)+1)≠0)).mp hit
  have hv : p^v ∣ ((r)^2+(r)+1) := pow_padicValNat_dvd
  have small : r < (sInf {root : ℕ | (7)^(v) ∣ root^2+root+1}) := bad.trans_le (monoRoot (by decide) pos nv)
  have short : r < 7^v := small.trans (rootInfo 7 v (by decide) (by omega)).2
  obtain ⟨hd,hdv,lower⟩ := scale v (by omega)
  have regular : ¬ p ∣ 2*r+1 := by
    intro div
    have divF : p ∣ ((r)^2+(r)+1) := (dvd_pow_self p pos.ne').trans hit
    have eq : (2*r+1)^2+3=4*((r)^2+(r)+1) := by ring
    have both : p ∣ (2*r+1)^2+3 := by rw [eq]; exact dvd_mul_of_dvd_right divF 4
    have three : p ∣ 3 := (Nat.dvd_add_iff_right (dvd_pow div (by decide : 2≠0))).mpr both
    exact (by omega : ¬ p≤3) (Nat.le_of_dvd (by decide) three)
  have least := symmetric_least hp (show r < p^(depth v) by omega)
    ((Nat.pow_dvd_pow p hdv).trans hv) regular
  rw [min_eq_left (by omega : r ≤ p^(depth v)-1-r)] at least
  have eqr := ((rootInfo p (depth v) pm hd).1).unique least
  exact ⟨v,nv,by change padicValNat p ((((sInf {root : ℕ | (p)^(depth v) ∣ root^2+root+1}))^2+((sInf {root : ℕ | (p)^(depth v) ∣ root^2+root+1}))+1)) = v ∧ (sInf {root : ℕ | (p)^(depth v) ∣ root^2+root+1}) < (sInf {root : ℕ | (7)^(v) ∣ root^2+root+1}); rw [eqr]; exact ⟨rfl,small⟩⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 18000 in
private theorem checkedBlocks (n p : ℕ) (hn : 128<n) (top : n≤4096) (member : p∈[31,37,43]) :
    (sInf {root : ℕ | (7)^(n) ∣ root^2+root+1}) ≤ (sInf {root : ℕ | (p)^(n) ∣ root^2+root+1}) := by
  let blocks : List (ℕ × ℕ) := [(129, 193), (194, 291), (292, 438), (439, 658), (659, 988), (989, 1483), (1484, 2226), (2227, 3340), (3341, 4096)]
  -- One Hensel root at the top exponent for each prime. Lower roots follow by reduction.
  let data : List (ℕ × ℕ) := [
    (31, 0xccadc7158d62e0e3d52b231d60dbfb16934accbb3d285081bf6d989b397b1c1d6d19d8eb0278c1891bba53b8362ee07010279c7c4927d7c520d576a361821c59f96ab0a924b79bf19257c49130272dd9e1ea8e98e970ada39cd75d492c6cb8ebacd49bdfaf1fb82eba837333e81cdc1022035eb9a236fdb36cabd092d9afbb19a27c7d66eb963511019113049e3756f171db05e69408e687cabc4116d22ba09268278f100b6e495f350d14ea233576e435671a816b0b0f6ddd3a4f9da09d2131bb7c7d42ff0c0fbf9adf0df8a2f4ccf9a2428a2374487072806ab87a91a3f87325e97c964e9afecec07fa304b118b64cb26de25e3aa022e68b31ed7528d94f52f6b999491dc02ce21dd8dc92f193a28dfc5ac9eab771217046b6191c5f3a3408034b2018b5b46ee4bb35dc7e72af1cd50ada6491ebf93ae2885355ae8f7662d4cf495ac60668cca1f71e44e1aa43cbe803fed74858687844e9c703bfbfb5bc26ab038860e42fcdef4652883b57607b4cdc93a1b0108e1e9fa3b08122086a3349d8bdf89c5c6531a171d384e7b2f04e5d41f58d15f8b7851007bd422b7b91be4e3456b3c510b6673153bf4ca7db69f3dcab5ad64cf0d0d54efe51f32b264c884687e4ba98b6cd42d12215d73810d7e4d104ef4c6185dae44fa43e1cf93d4f3306e0981b001afa51739f189a9e36823e8a28bc51d83fb6fdacfc6ecaf8a59cd2a27250ab47ccf6e4a0da32d57f4b33e53fd91a0f208bea7394fc5417257f823ef4616ba78a67a1bf9ff0d774a70344476332a74da6e77d1644333393d805f622220e9fd740e7f398182559881b36b8b4cab756804218d397e2a4e9de6d1e2919fe8e939be12cffde36903785eec02acc8183229ea21e9ae3d988b319061c6f44185568506de4c206dd27b310c0497b055efa6178ed1b0634b13289ca0f3efd169765c49e24152ccaa8359a136a719a420b08fb7a2cf0545fb4f9c6199da3fe3f15ca19d576115626e6a50adb16467b72e8224083c4cf979bf30ec5aa02539adee1031a60eb73bc2e05e0ba31b113807137fc045c2d400c141321a15307f97f09b38ac93cb3dedfaf8d273684961065190c7c37ea9b1b340b5d0833f15ffce18cca227b2251d899be0a6c9959ea68a6038171223219b4760da07898c9062f8b099a45e3d7e8823f7fa6fbabfc1e834045f846e69d57370c71ca162fd8607f057f4b70b082b3c088a86ab40781715505e18aa657f9de97e798ba2f17c2f6bba15334a8fc20e60061ff56202bc1d9edb1505abe2a99f068dbfbeb3a8b60d79d7c2fae3e150c86345756a0d4c506fe0626e49724b1cf8e8194b7bb93e86cf301adfdee42d3f4b5d97848ab54796f0208638f2ea430d09adc9a528fa44a66241864dfb61984b8b0d9d9677a5c06583c0caaf363a6d8e49cd5e216f2c51080665e59a7572be7125cc6f408969eda95ee3f42c43cefcbf326ff0d9411a9de357c7dedeee75e3db6f2d0144338d6387075d21ff7cddc9b4c86ffc5d949869376cbc28db65ccc0da86ddc98bc3b80b7ed95e0960a2ef35e72d2053fd7bb4890905e9ee5dfd8c422694068e6676b4ebcf46c9f913c701fdddaf396bba986712266019f4fbc2b065352e992545e17ba869a73e5e931c5cd7fcc683829eec3b36748f4717553362f7af5942e684b5da6908038246b35288e5063e4be1bda128534a9dc59a3912b60999513b30a2e998dae3c58bf880e40557f996cf34aae2372ed0b1b82aa24e9e030b005d43373771a058a2d4a42121e620fbd15906a43dfd0ce28b6b5f19775ab9386d89267a7878ae8c17e0882762c33b434e00425a1123283074d71b4feaeae6915bd51e91b1f131c4ab270ce67b34ab4435dd43eb77de55d29bd7d4c4c77cc7708ea334abb2b79dfdfe831433c0ccccdedbb9298cbc5f770748c5f88504f5ae15af6e381a5e3ecc6ffda9cdf25e3eb9931119335ab989c8dde9e8f6004859cae60061efcee2e53a6e5ed8cdb435e3fb88840e6705b5d0636c27d05e0b29c247d98d32efbe25490b10e5dcca41386b2577de4ee93a66c3e2a595d06e6fa8406f0933eb1b8a31912b4c60a963128a9264c3a9393abffc3fcd77a50530d0fb8aa991763ee8147a71dbad8dd21f831c647a974daa5c21d98edd7550a9becd645f152a3a7163cae1fd448294bf7e2b7694677fdbf048259906cf3e1b7ee8270c1042b040292171ff3c59e481f843f48abbd63cdd2b2d91ef182a3ccf320d4964fc1e7aa670ad780ac2bfa329f6249abe546a929e094b517db612af29366323f802f856fa9ceff2814066d19fa44bcce2d728e03d5a3c56d00e8b962935a208dd38f582712162ff707f905f141c96b6fbaced28d514267e4e878a0d3f69ff2853310d79c1ec72156ab145d4c85941590a8580ab8257ec2d682ec9b623f6acc83bb08e2a1fe7a33a9182ec4928a37dcf34165b850eff0f8c1b0104b1b41fa697eed62fc0e91b02021c7d75a61f41f6091f5547ba1c262f777e4d670b378ea6cbb231533c5c4a7ee2fab7a0f797a2a40dc6eb199b5d2a758cc3d7c4458cad28036dd5d2f8fe057583cc31f1f637355ac3cda5978bd8319a66fce99e27a351586d454bebc3b03d612aaa2d32ce46f92775a5a2c64f2ed27d0d470c0210a8aa9649ff7436847c68e6376f2468193660d5a26a9787ce3466f3917ee5b996f0700e90102441f5c00c8bc93d0d867f15b512f548292d6c338b3e07cd4020cdf2e2af37eea5ea5c432a3b3d856be90a92a7a76738e876f28db16b95521d1cc5b670af20de0655ecb16a9f9734053149f368b6634dd7b62ba2393080072a0a017350a16024afe94865dad85ffcea5ff468b768d7522d5be52d074e33e16367d24e1685a4c9f93e6e573abd4c7834ba7f55d570726c3983e0f0d6d94b858904180856edd7278f43a1b315714c1c7c84ef16e9c128d22f7a74a4bd206fda54a51920f9703274d20fc021d5c60a403cb5e4e905f90e19bab574c475d860fd4efa0e7616eab39ffdd82b7288e4d65e586e7e66647cca275d70ed0d440d1f3623bf7adb711d33f5288ea42d9dc0c376be0f9005f909fb11eb0684d1512231c5d9b930b84848e2209273102f085e8772ba44dd6c67bed9d2ebe04cf809a87c7259840b0fd1128cd1bad1b71b20a9225993a5f8e04455047f741ebb71279fb6babc6287b42f4f33912fc06c8f01ffc8ea1a6407f9a4561d30156d7907fe9c99c8db3d23ac27d4b2ba7ce0135b723a3561ba88228e29b83fd8bec79e70b35b04ca0be2e0de2d6539104d8372476cc36b6ba013d700a373662835b1bc1bf1a9caa816516aa19634fb6583e63b38ba57aa9f729adce26662032cc0b8dd57cf34dbc20f63d42a03ded79ba0ec56e02313ec6e84f7df33dafa8a22c00fc049328db6b94e13fb8c6afe879325c8fc7a558bd18e0ac58bb845d89005c826da104115eabe9caa3415f484092d132a9a30bf44f973fd001f93d6c90bfb1f43366fdfb2d29ef6015c04d3fa1092149526c3199b9e2e773c237a72622e8f5830fc872d66f67fefe3244cd47460e2cb6b8f03cd0b945edc),
    (37, 0xcf11c6a20285b6710c7e4ff47df68b53b1aa41643f4018ee9fd63d41da56d79d3a28e6ba2ca28208b03b148e11d807eda9878962ae5a3d93d2753352c749eacce8f1cf49ec340ea0efc6131d8faefe59b7c4e349f25dd6e2b36f65bb272bb5d5064660e8e43913bbc43ecb0023335af777d088a368bd3c6f7948ef184cbdda60659eb954f612aa82da394b392d86b38c4d2aa3735ae8583cf89afd84f7d27a78ec6a7decbf570012847178c1c3321281f246cd983ba3c8f30e5f9e2d11ef67d8ebc70ea95652bce226208caff007aa84dee5db6978553a8f46955f5c4e65b460e8b6ae2993ef9834df254fbe3552c539da81b92f92309b05cfc6469035f48b1ba357d475b8b4c5540b1f5813d94d2f0fd7b7c87376cb555f2210e5df2695d08e96a6af3634088f7af9adcf982751d03804c6034e0c8c7fed9fc91ac3bb01c2005670390d3f44af1ca50fdf30d28d6edbd5a45675ec92c04386e38dab8ca909ed53ad3b74f50dfc5904c62bcd642bfa2c7821425eccb03caa6f4c688dfd369e507c839605d1b56cc830836da1bb58caa8a9f1f02fa5de35e523153a79cad29c7448f7fc6d61018fc50cd3f9de36df312199b1783b8e011f09a8c469240d7d5ffdcae6559dc5a4af6315c3c1ae8d33fa8d22c71d27ba259b6c51c69b6739f577610b60c460e055be5e736ea8cbf563f2d7991ca93d87c99c5395f9eeee88ff1efed3b5069ed11924b4e2b2e17d8ed958e58aecbd6f44104d96c669dcdd514b98ee103ae213886ed0ede78e52d9fa8fb4f06dc81d06eb218eb3775073adc74de975d2936f836b16eb13ce3b6bed9e244d46c067ff5f44f0d4e4951dd96e298a621c0d12ee8ebfc3adfe2ab53bcfc0eebe25ecd0104c50472758d27d3b1e282a9a6c9ceabee9ee98bfef1b07b424b7e2415f8b7612c2f6bce8031f60f329ade757f3f26c86ffa2337cad70848106df9acbe720dce68f7ed771f9e2f2d2c9178ca0c6d2eb7ba24dee7bc4ef2bafaa0e6f669b5ec5087bd20124cc4fd5f223422419420bfd43db39ed36c36f77bd9dbf8118da8501a3928599ffeb33a76c846862cbc616e1aa75c3c970ca837ca855cc3cf823bac44bf8115a805f7fbc2f6b5a4c9c38a5ac3f3271066ff5e8b07105023f550434ed3a5c1722e9d9979d997127688b76bdbcdedb3d9fd8c6e58c2aadfe0cd2211ab8612334a87dfa2f938e35340f4aee10f3d955404afdd39532ab4ccc5c90b7422c43b13639ae7dc9893e2467af3b8e62b89e2764360d0987b94c78628d4681b3206283fbdb1cefa36cbb9b71475d69134d4cae1641ac535e1cf2cc8e756fb4adba1865a7e673926601ce5ad9967a2667516afe6ffe869241350ef3b00ca6726853243a65e0bf9f9c44915cd5fe93d3f7af3f9971d1dc0396126878809acf06727b75831e7cd63eae4097c017bdd5d921826960bc75f1e10defdd2123197fa6ff93eafbf3b21a5adfe12e06dea74f0b2587a6d121e2b2c4c7b5c73d5647a41e4e429218306f7a5ccf281e4829f8bfbd60a1aaa901560f2aedd0aa63746565177c1c9fbf2d08085681195fc4c923711058178cf98b1d72dbc56df75a3002e8429d546bc196b9e437d1d2c7141e1584db614950d7f9bb768ae0e6fb9080bf7110f98feb93b04dc464416e748992ceced0c103188de9801fcc50bde04aff87260654e8f6306ab7398e35722be706a44ec85d8454fc88e4b2db6ed375c071c6f19d8a6b714f2b29e29ca85d68fa1e4c2937992fd071e1b3a741cbbe8d68bcb1b59faa6fe28b9494662b26854599702d793973434babe61dc3ca96b2dc05456024429424ac136bb21dbb1cb57786afe3bbede80aacf4578a071e15a5800be1a6d1bd08b536c7d4a712059e7654793d30cf86e5a39938c7c0db8c20c8bdf94249ee2a7ceb1c12034cf908e777f055c6dc19ce53cbd2ab92e72d04405c47b7b8508eba4cca85c55ff0c4198bcc8388bac5312d55eaa9229acf0c049ccc0d91e51e2e1256cdab4c71a172b6b54bdf39a1f2e75d5f4b9cd92f18a29425b66541a0abcbff8c3086b17f3fe1a7854e189a27ff11616659f1778d44b763daf634e683084ce2ae78b0b3b6fdcc4c0c813bc5d48b78850bd6af6f7b47b6be387e14e533302dddd02d00aee97a2ad1f5be9a49c7a12a01c58296249056635660fff4f78e63f7b7542a497bbf9e481b9fc1dd94a3514b35525423e9304423b4c8c2fef6011f64908df8e69473b2326119904d96bfa60bd62e1fa14da28ecd4b8593b507e31cfdf6f26c597ab58c73c598ae1f210a472505d381ef0f5a8fd144faa18370cff5b7c52a9e083db9fc935414fe92c302463023ade7508249dea4744b3aa52f4ac6111a5e6dc33ca37269796d1ebbb09cee33362a7736541edc686775e0b16d88f413ee7154496bd21723fe5e7124329b3510826ba5514461398f50b3c2a59321bd5a37cccb5cf26034e9d7c60842f73b4d7da1820820cd29cb5ae500b86e90f6409deebe74191a98208df220234c5ef27d19cad7d49515b19a360b6fcf34705ed64dd8e77bdcf03961d6073296ecc336955b16173fe1954f90c5f4a8829248bdb81bb0f10c5ceb549f401b03d7b0a8bacadc86b43e6222c618e8fdbe0061bd72b88f3552abae28770b930758c307bbd78323e1ca3f1ac7ca700f2729fe3aededb51b5292139bc8da9515f7d2565980ee05da26af33f7500613c9e76561f8147fe1fd58720cca7260d9ab4cca82032400f604ce03eac09f96ab3afef6df507fb64d27d81dad0f0fa2ba81de11b724e0a9a2a7fea4546ae419829c2ec190f0967e55b324baf89cad2729a384e1c47f9232abf8812a06c4145ef9e58383031ab07d56dc8f6a98aff6ada5833e1510d052e0f61d0bc87ad3769acc6031e58cf79075c5a97481e65b7f90a5e3f439eab8c2789704aa3e57828a80704f0f4e5b36b4f67844a793bf35261e7dea1faaafe54ebb09273333340db8e337e76b94b9b6f5eb871de8d5651efabd9d76cd0d18548505afe9049e553448d23a57e54ec03d65de63b211eaa40389dd5aaffbbbe4c4bc8ac225494fb8e0fc2b3624ca6cdc6529cdaabb4bf6a0d7f53f075e90f826d4132e35e2164c067468fda18d2c1c38dd086876cd110d22761f33a952ec8fcb14332128a1bf927fd7bef599b2dc7405c417bf11e8dbb87ac9bc2d8dfbb14c97453a9a6a9aabde6e3b152128dd57555490f9f7a77dcbb1d5c9fd52197fec7c2854d2745502cd6eaef3d6c639db7ef1fad6bf8da624fd03c0a38c7651e21769d63437da1999d05c1bcad2e4ab987c10a0d6cd454c4a7609240cf4062bb47b0120dd2ca3b270f96b5bdcf865e94236ca736b0ad813f65b36c38722e5f16b0d27b4b2578aa6108a1918fa260acc77c65fba1246d886127f0ac73a9a76b132d256d4de8876baac74d8e86693e16ee702e7681513cd7db367d4d865fe54ec8ad29ffbeb18e2e0481b7cbe00d12f2f73111277c3f72f5732359255211db0fe592c204c4ca74b29d67142094572ef46e24d4ce1e989b8a129fb48127add8f128245ba4c3d6d0276298f9bc9d3e8ea9d31930b39136cc9079ce3d638d077e471403dd172ee3aa9ef05b39358f15afad1b3ded26da3e95b26301fb4b8a87fa5559dfa916f96a76bdfc64bd5a42d08bda29734384ad84f9b136836c0783401aa0394bffad2eab8d89d8dc6c2d8f77105fb38ec4fe8cd2cae0c523117a261c506317dcdbe40cb3920e3e6e16961c99488ee9b082d3b47),
    (43, 0x31249d3dc0a57c938484747a5db7b2d0ef74aa9aa8a7e80f4a9b1cafa8aad502a7ebee7c8e2b34294286a99e504fe936b3180812115844ca0abb52a93a5dc7651a71318c01d4f6cfe8b1482c230ea896d6b55b3b267c439d4b33889b8fe865f046396b4b712a96c8dda2e982753a87fba4e2d681362c46d1ded17c2175700653efa6928f5f6f0028662262a9473d21ccc73981466fa0f2131274f2acd3aed868362b2d1fcf11d22610325cbee46a64f30a4d06de7f1812bf395eb368b8e3547634f0fcb5d3d3ae52fb88631756ad4ba2a19867200cc1a0b80abbdf06440d0ca70181d60b1f85a97eeace9dc662fe11ee687656aea74457028791190305f111455be12c2237efd4f3d7b00722ef427e94e6c48854cab98361b9860f1ba3d250966ff7a7f701be786af73a857e87b03e7f7552278ecb4acedba864e0393415c75e7fe923fc51ecabb52c3acf4f9e890fa1e5d67f296a6c60048ec72a78125cfa6e6b037c8aabeba4e662247bb8a6f6b1a26e2ac8759251a9bbfc30621acbb4cc41b568d6afbde0232a606d18fad887e0aa589f674b32c4f64fddd541e754f89d74d4fd6a913e915c645fcd94436094d99ab50a1aa48959163cfe5bdd9e92811ee9e9985f19011c42ada41da347f35908054f0f370c60ab02484d5a7a60bb6b86af8d9347426733828ee514c48899385121b64ffd2d6c56ed5e7dff1fce32ce0b6209424ca91714ad667541ad99414ade109152a8dd5b05e003b39c4395ef84dedf9f556fe79a9be48606bdaa0e35f5f8168e4f6c015af411e72f0c72fc2eef6045ec982185adedeeffe39d39afcf3e439fbde0a93febc0cc127fc7ad9ca593fe25e8ed5184667e0ea312c5a1d50f660abf6edf03573dc90f28f02b3063787a12371b47eaa84f988bb5a8ee2b415ed16fa0572867487cd0e8725c5b3f8953474b055ab380fc962887ab129bb382e2f59a9dc324bfc90bcd0a80c1c76a80aa440b738e69b7b52ac8d6f3e0a17a34cea92eceb8266a3b940d32a209cc366ca44722a4459860c861098ba0402f3a93f501ab811a6f471b9dc6b79e366cfd8543fb587c90a33c5b0190f97b65a437b54a8e40b06ec92d6f599e8d760cfac125c5343152f232fa75b703fa25844edb45ebf1c61c71cae29673429fedb4ccd3baaf5f1edc2db759acc1650d24359c6d13b0d592cb2747d9ed8929e3bff4821c1673b6bec1dc21787a49f1f2b87ffb56adfcf603621a77154567a3d6a3d89de6da20d6559822a113985a67a28806d0c0171ee988198fc51f7ad82013291e467f4ee45988d577f00d4b96ad8d43c6ce62c766516a592be89ae929ae5c750c29b0f42229b5bc1422554fd0f76be68a39bfbe39cf0effc0fd79f173c0f46b8d935d595c74264ca3ee2486232c4b07a7b72d7cb0ea3eebcc9f42c0d0f8ed6bb140ef3e691dd74ac67058434cab448b90ea82705be00855545b79d9cfee675c892771f6fbf90851259a422182317e887918e5cfc6873fa1f28ea44b20360ddb03fbcf560bad45724e1327bb650d403b77b1f0af51610ae7b0521b5af92509408eda4dd20a3e6505191571aac952eda273e2c9457f675c6e7dc41eb41bb89b8fbeaf73bf9fcb1494ba0cd2d70bfab95a65eaccb24f93f537d333974740818e9c0517f8d7a2ce86ec9964074721cc54d32f79ea97a95d695554787cfd8814ff73aeebbb6b3fb9f69b0afbaa7f978d04bcb58a5ece649b3f29a793166dadcd1b6a2b651ab2693ab6102bc0ba47c1d0d1edaae4a98749a85e71eef172994d7635c3c2e54f703c8829c5526ff35ee9fd677d8d0d1c508164ec68f6fb7201ca5a2b4090327f2695ce4ea3d5430c3fe71d177ad8e41fce1d952b3346d88ac9773002b662d7fb32549850b7803a9c32a98fac1f8a1edf38687350d8361cca594327b6d92c67fe5fad5cce65a6741d64b6050394281cb52e05c96c38f72da027cd4a62b166f8796ea3e2fa81eca93ae5f44625f29caef72bcea12cfdc7a816f36bc309f5f4e8037cffe090e27447fc7164b89597e5403b7a6e598d78a27ec62be9d6983e3072d55158a2a61b05b0293b44772084ae0746af5f9809b5899eefa93cf101c5f029940901efab9757aa47813d1092685169c12d9ed068f39101f9f140bb3efccb5c973639f10099ec21b615c3a4a8c8aa3242d3c84224345f99eab7e59415851fb8d3a20ba2c2c0a0fce1f51e9d66604b9ca5a2406b3a3a7df7a490d4ab1e5858f1e8c1b0e6b8c3b71a9343180309f057469513f8bc5822c865a4028034ce883eecc0519074d2d5cd22c5c345a5ca20f46834b3cbcf1c5ee1d4a67801beabcc33b83b47141270d03eef8b4e46d7a8d4b47c138274962c411ad271564e9bf6c17039a0dbad43bbb1757571e2e83182acab97f83665dbd27dfac0c6fd7e91e40c742d960c0818ba11bd1c72b22776649e25347e4e800588b7e6e87f764aff12139014587252549cb573391d53317032684d30a0b7051678099b53726d9a2ae332c5902b0f7f436f53791e4a85797097f92d6343320dae1b03e03816dd675accb30bf40c01bfa23a8bbf69c8c40e424822c528b0751b8bc17688df44acfed799d30598aaed8164bc44eb3837374d2b97de5ad93d6294266b901fb520d16536746a160347384a232235a8174b81a23ad32121d706ce55597921951b148c796d6112579dc5142ae4afa8688f0d2c1c3e503805fab75cffebac07e8938d7457bf69ccb828ef6b600218bbc2414f9e2c8819dcc65786ca1ee9d9653d1eb854dc899cf706a8289003f74956d466c03124949e19e1964c6ae684c73ac8a726b9999e97ded96d42c7682327b231dd66aa05f6e49210021857ca03b0fba0580f9afc599938b7d082b4c9190cc1fc7b5881817ff70faab791b2f450148c69b2abcf585f4f26ae87ef1d5add585a3145ab85fccfe3e6c42a314fce53083bfaf2c32399e89118a7105dfbad12e67c85d0e6624ca490d9cbf005dca5d9de94a7b226a616bbc8985401e68968959be98b32f481addf39b11d1e4c141a5dcaf4a637dd362f395a803ba384a1b0026c04ea930b4ba3d64fd89d7035bdf73802068acbf230f4c4475f9859223209fe223c9ec4969c9d8c0784347da4a3c3ec6fd442ce87ca35572e43333e117cab6b4ca0aa617cbaeb64b027cae20a04880b77cd9718514665f89745cb8602f9e4b9347b38619b302a4eabae925f74de3f87b258f26cb37ee32d32083a27ba80420166292acea7bfa99c7f0b87ee900c494914e650648f6556fe8936b1c97066790425c780eb3b4a0b1cb601f085c207b1e443cb29fff2efd1d4f5656210e94d2821425a5259c361072fd876580d93072e269f4978238bab7dd46da01b141d16ef92b04429e6a8b50c045ed51b568bb950e2bd80621589f5e8246354b66c721b8338863d01e8239e32f311dc8b24c2573dfbb506f430496061bc44f08214d595fe6fcd27fc094c46f6fe07bd02da36edf65449f43c38622e066fce03d6e757e76a52f5d69e2e74e2c9aa642d4a0a1e46136d2404f299cba2167cc1eaedf0b5f51daa1f68ba887962587f0e6b7f91cbccbe35a81ed7916138f8892e76e5852ae2b1c2f2850b92ce1fde901bed3fb3e9e969cef696ea6f49fd0329010f0b085b0c1a84c1acab5d21e29e3e82b91fd6cb566f77a548ee42d6e937867a0810a1ad386da1ebf92e5081fe5fa6955cc7b7b48ee5affb1ba2c48e5e46d10aa08dc2bb9181cc893bed091302052f09b74022b153c21af6e1a63db8032833e58a4f4c7d9019aa919216ba7bee3f1d9d222b411b51027088baa72d64234abe816927990a23eeecfcdbcb39bdbdeec77cb84079b47f50de80e38b0be9ed1505ac893996ee61294d5786408c5f9aa29c3f3cb1db1a14974ef293bf89f1e2efc49b6493d30)]
  let lower (p r a : ℕ) := min (r % p^a) (p^a - 1 - r % p^a)
  have covers (i : Fin 4097) : decide (i.val ≤ 128) || blocks.any
      (fun z => decide (z.1 ≤ i.val ∧ i.val ≤ z.2)) = true := by
    revert i; decide +kernel
  have hc := covers ⟨n,by omega⟩
  simp only [show ¬ n≤128 by omega,decide_false,Bool.false_or,List.any_eq_true,decide_eq_true_eq] at hc
  obtain ⟨ab,inside,alo,bhi⟩ := hc
  have dataOK : data.all (fun z => decide (z.1.Prime ∧ z.1^4096 ∣ ((z.2)^2+(z.2)+1) ∧ ¬ z.1 ∣ 2*z.2+1) &&
      blocks.all (fun ab => decide (0<ab.1 ∧ ab.1≤4096 ∧ 7^ab.2 ≤ lower z.1 z.2 ab.1))) = true := by
    decide +kernel
  have mapped : p∈ data.map Prod.fst := by simpa only [show data.map Prod.fst=[31,37,43] by rfl] using member
  obtain ⟨z,hz,hp⟩ := List.mem_map.mp mapped
  have pair := Bool.and_eq_true_iff.mp ((List.all_eq_true.mp dataOK) z hz)
  obtain ⟨prime,hit,reg⟩ := of_decide_eq_true pair.1
  obtain ⟨positive,inRange,bound⟩ := of_decide_eq_true ((List.all_eq_true.mp pair.2) ab inside)
  have least := reduced_root_least prime positive inRange hit reg
  have id : (sInf {root : ℕ | (p)^(ab.1) ∣ root^2+root+1}) = lower z.1 z.2 ab.1 := by
    rw [←hp]; exact (isLeast_csInf ⟨_,least.1⟩).unique least
  calc
    (sInf {root : ℕ | (7)^(n) ∣ root^2+root+1}) ≤ 7^n := (rootInfo 7 n (by decide) (by omega)).2.le
    _ ≤ 7^ab.2 := Nat.pow_le_pow_right (by decide) bhi
    _ ≤ (sInf {root : ℕ | (p)^(ab.1) ∣ root^2+root+1}) := id ▸ bound
    _ ≤ (sInf {root : ℕ | (p)^(n) ∣ root^2+root+1}) := monoRoot (List.mem_cons_of_mem _ member) positive alo


/-- For 31 only the exact terminal valuations at roots already visible at
depth 4(floor(v/7)+1) need testing. -/
def H1 : Prop := ∀ v : ℕ, 4096 < v →
  let r := (sInf {root : ℕ | (31)^(4*(v/7+1)) ∣ root^2+root+1})
  padicValNat 31 (((r)^2+(r)+1)) = v → (sInf {root : ℕ | (7)^(v) ∣ root^2+root+1}) ≤ r

/-- The larger primes admit the shorter depth 6(floor(v/11)+1). -/
def H2 : Prop := ∀ p v : ℕ, p ∈ [37,43] → 4096 < v →
  let r := (sInf {root : ℕ | (p)^(6*(v/11+1)) ∣ root^2+root+1})
  padicValNat p (((r)^2+(r)+1)) = v → (sInf {root : ℕ | (7)^(v) ∣ root^2+root+1}) ≤ r

theorem main : H1 → H2 → OMA.R_oeis_a372457_R2.H2 := by
  intro small large n p hn member
  by_cases finite : n≤4096
  · exact checkedBlocks n p hn finite member
  by_contra! bad
  by_cases is31 : p=31
  · subst p
    have scale (v : ℕ) (hv : 4096<v) : 0<4*(v/7+1) ∧ 4*(v/7+1)≤v ∧
        2*7^v≤31^(4*(v/7+1)) :=
      ⟨by omega,by omega,depthBound 31 v 7 4 (by decide) (by decide) (by decide)⟩
    obtain ⟨v,hv,test,lt⟩ := terminal 31 n member (by omega) bad _ scale
    exact (not_le_of_gt lt) (small v (by omega) test)
  · have pm : p∈[37,43] := (List.mem_cons.mp member).resolve_left is31
    have scale (v : ℕ) (hv : 4096<v) : 0<6*(v/11+1) ∧ 6*(v/11+1)≤v ∧
        2*7^v≤p^(6*(v/11+1)) := by
      refine ⟨by omega,by omega,depthBound p v 11 6 (by decide) ?_ ?_⟩ <;>
        simp only [List.mem_cons,List.not_mem_nil,or_false] at pm <;>
        rcases pm with rfl|rfl <;> decide
    obtain ⟨v,hv,test,lt⟩ := terminal p n member (by omega) bad _ scale
    exact (not_le_of_gt lt) (large p v pm (by omega) test)

end OMA.R_oeis_a372457_R2_H2_R1
