import OMAReductions.R_oeis_a376055_R1_H1_R1

/-!
For each state the audit checks that its modulus retains both the coefficient and
the gap, and that the gap divides the square.  When the gap divides twice the
representative, the full modulus survives the floor update. Otherwise remove the
gap from the modulus. The large initial modulus is the least common multiple of
the positive integers through 10033, multiplied by an extra power of two.
-/

open OMA.R_oeis_a376055_R1_H1_R1

private def seed : ℕ := 29707182251546484732330051742641208516065119792980965982393241917117259102624829625474696405819175864857712239861137448610204895307756550750172053868067482022465663116213160895538737385168224033696867289241069964777775

private def coefficient (i : ℕ) := 2*i+33

private def gap (i d : ℕ) := coefficient i - d % coefficient i

private def denominator : ℕ → ℕ := Nat.rec seed fun i d => d + d^2/gap i d

private def audit : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => true
  | r+1, i, M, d =>
    let t := gap i d
    let B := if (2*d)%t = 0 then M else M/t
    decide (M % coefficient i = 0 ∧ M%t = 0 ∧ (d%t)^2 % t = 0) &&
      audit r (i+1) B ((d+d^2/t)%B)

private theorem audit_sound (D : ℕ → ℕ)
    (step : ∀ i, D (i+1) = D i + (D i)^2 / gap i (D i)) (r i M d : ℕ)
    (hD : D i % M = d) (ok : audit r i M d = true) :
    ∀ n : ℕ, i ≤ n → n < i+r → gap n (D n) ∣ (D n)^2 := by
  induction r generalizing i M d with
  | zero => omega
  | succ r ih =>
    let c := coefficient i
    let t := gap i d
    let B := if (2*d)%t = 0 then M else M/t
    change (decide (M%c = 0 ∧ M%t = 0 ∧ (d%t)^2 % t = 0) &&
        audit r (i+1) B ((d+d^2/t)%B)) = true at ok
    obtain ⟨check,rest⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨hc, htM, hex⟩ := of_decide_eq_true check
    have hcpos : 0 < c := by dsimp [c,coefficient]; omega
    have htpos : 0 < t := Nat.sub_pos_of_lt (Nat.mod_lt d hcpos)
    have heq : D i ≡ d [MOD M] := by
      exact (Nat.mod_modEq _ _).symm.trans (hD ▸ Nat.ModEq.refl _)
    have hc' : c ∣ M := Nat.dvd_iff_mod_eq_zero.mpr hc
    have ht' : t ∣ M := Nat.dvd_iff_mod_eq_zero.mpr htM
    have hg : gap i (D i) = t := by
      change c - D i % c = c - d%c
      rw [show D i % c = d%c from heq.of_dvd hc']
    have exactStep : gap i (D i) ∣ (D i)^2 := by
      rw [hg,Nat.dvd_iff_mod_eq_zero]
      have h := (heq.of_dvd ht').pow 2
      change (D i)^2 % t = d^2 % t at h
      rw [h, Nat.pow_mod]
      exact hex
    have next : (D i + (D i)^2/t) ≡ (d+d^2/t) [MOD B] := by
      by_cases good : (2*d)%t = 0
      · change _ ≡ _ [MOD (if _ then _ else _)]
        rw [if_pos good]
        exact update_mod htpos (one_mul M).symm hD (by simpa using Nat.dvd_iff_mod_eq_zero.mpr good) (by simpa)
      · change _ ≡ _ [MOD (if _ then _ else _)]
        rw [if_neg good]
        exact update_mod htpos (Nat.mul_div_cancel' ht').symm hD (dvd_mul_right _ _) (dvd_mul_right _ _)
    intro n hlo hhi
    by_cases h : n = i
    · simpa only [h] using exactStep
    · exact ih (i+1) B ((d+d^2/t)%B) (by rw [step i,hg]; exact next) rest n (by omega) (by omega)

private def precision : ℕ := 0x1cf3295b730e4d98e8b317863b6635693d4191fa60300a18f366d345ba838c8b02a3b434926ea48c890903f9be469f0ce82546516481ca0679905180e3b3f5c7d2224901f45203b3676154151198d5d816412a6645de72adccacec1cce9af48057e6c3c1ad70be67322ba0b8bbd5a8c7244513baa373e95fa2aab7358c5f39dda21a3302ac2281d655c1d320e425b85a9a5d3906edc1b1be963907c1492d5065bc3f44b9d7973b6fff9c8c8f41416f49956fbe2ac17a9c20c3c0285dbfdbf031c2d4f57cf646b581f9e3739f6cdb506b0c4fa3003b248ab0edab5f56efd03b2713b35f438aeaf203d96b94a9df7d46dc4d6575ab7ea7d72012efe5508b55659a4b5634efc22604194dfafef0d8d6edcf14c863eb03fffeb0d69b56a1bcab5b3cee2011ab855cce73f003291caa0585945937ad14a6fd619c642b2834bded908cb3d735a8f90ae5826002278deedfcdd40af846a1f251173756590d5fb514dbeee916c9886bf65f67432273b85cfde14471425bdfdcbb916b0b54a3925c45dafa4342b736fd509ede5ed38ab6615c0e222f3536460f49fe387b37e6a357f8346a7a3ceeb839469b10b88eb0d254eb14828c52cb6890a50888bca980d139c4a6b8ee4d6ce78e59234fd0747547d9aecaea11924a80118646144a051ff6aa4a7b4d165ec4c42f6edf2037430ac1e4232cf655b84f1437b1fe808a8fc3ae50069f40f194bb8e626d367b771391899b1c8635de962772756453a1be32e2f537254c92bad527b33c3412d35b5ff572b991e689b269a46bbd53e8de0f2b4a8ecee26efd7b974cede4ef0be85e05e24633f14161d6457abd6644d517c3ae2d3f053cf9cc2b0d97dff04a0294a4792e15856c5c64b9c161398f720195ef825b2fe55185b35da1536b33eef28ba69463f772a9e3c838b6ee627d40817549a9e873ef15d61c8828beb24c729b61e8869e4d1b3b3b44a4cc8148187d0d8125d751a6c1852f1eb17458dec2f463aa73f5608c5aef5b6ccd3a9fc438b0debd7af5f6235a65a399524b851723dbfa27518deae48324b2d07bb46d6d85bee41ce27743f6adcb7f2563554dca3bc97b60528bb41b959588cf705a73cee96aefd73e75ccb2459812e6d7367ec537dce5b3832a0a2dbcc6a74c5bc5209d360892af21d8ebb7d3961597cf5515971ab959799e4a659a4c74f1467dfddb4fdf4afe4ba9ccfde7717545316ffa4a6d9acd576d8130663449a537b0b2d8f6c84394e013dea4e5c7f583e06323a27722598a45c0905c440e17b80822943fc43e54c881d10475796bf5b5c8557843d237cb2384a328f35254f393d59c6c58a32df1f3f227da175636a84320aee786ce57b3a0a454034573dea5d4829e750b7a57c76f59d638e7427b7554ab735c5f33438990b4754963dbc3c74446cfee74e0d5cfa68f0ee8bda28700979eaae124978fc4814f92f4d6b376ac7dfbddcbb095710b636db4aa61265e2ee630fd71d2c4ce087678733161816b7ae3327e00241de1a8c7736458fbb8c6f03ab81a65b15b21d366e3d0d8a21ee0aa897ac5177f7b9a6768f489a15ae4a8fbd142e3f68373181b7624991ecee24452df2a93f0fba0c31b20912871e30879bb32e462d3e3e3a536ed6a13d8334a5d86a4a9e1e00a2a5a01a30c4480f1ee9087ed79d3d1a7c3e03903e824b40d43a1f50e8180de33aa9803f61cb4fad791bbc7cdf710ef838245c03ddd5b4d932e0905a458f53098c0e6bb8d00172743a13cd314d38bf90c7439e2fc776339b2b8edb37ea30930faff86f08ab42b69a8a37408cbf171a3313f8023a44818728b7abacb7756bf42dd906c842f9ce963d1f5a52b56a5a74ae1a82cb54c5b01b537255a70b84fa7815fc20604b23a234f4a70c2beeff4d68792bdf830851d02439f128fcd57678b2b41ae769de4e1c2cdce80cd436c529c09512823381ab08c636bcb0116142113ba933cf75ab0bd600271cd3696f8c1fb02a9fc31693605a2e691b0a96eab2764a64f3f7723336653bedd64fc3b72822fc5c2a2e14772edbd926f02b3aadcc6ace9c366dce42725f5586f8da20fa89ab662d0677312036d334e68529bf36341dfb8f56ce7ed414cceccf182430824250ad2b9a68083122b1395a221f6df9459bf902dd73ffbc8281d6aa13409ebdcd05929935da5caf671af3eccfe86262a7a4d41cc3f3877769ada59ef394750a95a248f4867338e2104a8dcdad8c5287dec791b1c934b8710f6414a4be1fc61a47091141ef33073a22ea2f6de8e23b0daa5eb684277355e5f152824105de79af98b4b986388ace02ce2cfb9312c77e62c1aa76fcd419754c58641dc503b508fbe4cc3fa27e425266c84aac290fccb1ef1ec1c504d18b0535ee5af1600976da76332a6594809996cb5238504d67750a87d278469540702fc9ebffa98ba4d65d4bb9bef0fc0654a31d89371acdc69b8c1b153818848d0519a62e33e288c31e7e1d4dc5362e0d2a0e9a961be2e7e1c8457c8aa11d8d774a463aa4e963752d24cae7ec6f28c94031b6ef06128596f774eae4320ee0000000000000000000

set_option maxRecDepth 100000 in
private theorem exact_prefix : audit 5000 0 precision (seed % precision) = true := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a376055_R1_H1_R1.H1 := by
  intro n hn
  exact audit_sound denominator (fun _ => rfl) 5000 0 precision (seed%precision)
    rfl exact_prefix n (Nat.zero_le _) hn
