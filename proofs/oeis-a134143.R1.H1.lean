import OMAReductions.R_oeis_a134143_R1
import Mathlib

namespace K3G

def PP (x : Nat) : Prop := 2 ≤ x ∧ ∀ m, 2 ≤ m → m < x → ¬ m ∣ x

def tl (d : Nat) : Nat → Nat
  | 0 => (2 ^ (d - 1) - 1) <<< 1
  | k + 1 => tl d k ||| (tl d k <<< (d * 2 ^ k))

theorem tl_sound (d : Nat) (hd : 1 ≤ d) : ∀ k j, (tl d k).testBit j = true → j % d ≠ 0 := by
  intro k
  induction k with
  | zero =>
    intro j h
    simp only [tl, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one, Bool.and_eq_true,
      decide_eq_true_eq] at h
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  | succ k ih =>
    intro j h
    simp only [tl, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq] at h
    rcases h with h | ⟨hle, h⟩
    · exact ih j h
    · have h2 := ih _ h
      have he : j = (j - d * 2 ^ k) + 2 ^ k * d := by
        rw [Nat.mul_comm (2 ^ k) d]; omega
      rw [he, Nat.add_mul_mod_self_right]
      exact h2

def svg (N : Nat) : List Nat → Nat
  | [] => ((2 ^ N - 1) >>> 2) <<< 2
  | d :: ds => (tl d (Nat.log2 (N / d) + 1) ||| 2 ^ d) &&& svg N ds

theorem svg_sound (N : Nat) : ∀ (ds : List Nat) (j : Nat), (svg N ds).testBit j = true →
    2 ≤ j ∧ j < N ∧ ∀ d ∈ ds, 1 ≤ d → (j % d ≠ 0 ∨ j = d) := by
  intro ds
  induction ds with
  | nil =>
    intro j h
    simp only [svg, Nat.testBit_shiftLeft, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one,
      Bool.and_eq_true, decide_eq_true_eq] at h
    have hr : 2 ≤ j ∧ j < N := ⟨h.1, by omega⟩
    refine ⟨hr.1, hr.2, ?_⟩
    intro d hd
    exact absurd hd List.not_mem_nil
  | cons a ds ih =>
    intro j h
    simp only [svg, Nat.testBit_and, Nat.testBit_or, Nat.testBit_two_pow, Bool.and_eq_true,
      Bool.or_eq_true, decide_eq_true_eq] at h
    obtain ⟨h1, h2, h3⟩ := ih j h.2
    refine ⟨h1, h2, ?_⟩
    intro d hd hd1
    rcases List.mem_cons.mp hd with rfl | hd
    · rcases h.1 with h4 | h4
      · exact Or.inl (tl_sound d hd1 _ j h4)
      · exact Or.inr h4.symm
    · exact h3 d hd hd1

theorem pp_of_nodiv (B x : Nat) (h1 : 2 ≤ x) (h2 : x < B * B)
    (h3 : ∀ d, 2 ≤ d → d < B → x % d ≠ 0 ∨ x = d) : PP x := by
  refine ⟨h1, ?_⟩
  intro m hm hmx hdvd
  obtain ⟨k, hk⟩ := hdvd
  rcases Nat.lt_or_ge m B with hB | hB
  · rcases h3 m hm hB with h | h
    · exact h (by rw [hk]; exact Nat.mul_mod_right _ _)
    · omega
  · have hk2 : 2 ≤ k := by
      rcases k with _ | _ | k
      · simp only [Nat.mul_zero] at hk; omega
      · simp only [Nat.zero_add, Nat.mul_one] at hk; omega
      · omega
    have hkB : k < B := by
      rcases Nat.lt_or_ge k B with h | h
      · exact h
      · have : B * B ≤ m * k := Nat.mul_le_mul hB h
        omega
    have hkx : k < x := by
      have : 2 * k ≤ m * k := Nat.mul_le_mul_right k hm
      omega
    rcases h3 k hk2 hkB with h | h
    · exact h (by rw [hk, Nat.mul_comm]; exact Nat.mul_mod_right _ _)
    · omega

theorem svg_pp (B N x : Nat) (hN : N ≤ B * B) (h : (svg N (List.range' 2 (B - 2))).testBit x = true) :
    PP x ∧ x < N := by
  obtain ⟨h1, h2, h3⟩ := svg_sound N _ x h
  refine ⟨pp_of_nodiv B x h1 (by omega) ?_, h2⟩
  intro d hd1 hd2
  exact h3 d (List.mem_range'_1.mpr ⟨hd1, by omega⟩) (by omega)

theorem tl_complete (d : Nat) (hd : 1 ≤ d) : ∀ k j, j % d ≠ 0 → j < d * 2 ^ k →
    (tl d k).testBit j = true := by
  intro k
  induction k with
  | zero =>
    intro j h1 h2
    rw [Nat.pow_zero, Nat.mul_one] at h2
    rw [Nat.mod_eq_of_lt h2] at h1
    simp only [tl, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one, Bool.and_eq_true,
      decide_eq_true_eq]
    omega
  | succ k ih =>
    intro j h1 h2
    simp only [tl, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq]
    rw [Nat.pow_succ, ← Nat.mul_assoc] at h2
    rcases Nat.lt_or_ge j (d * 2 ^ k) with h | h
    · exact Or.inl (ih j h1 h)
    · refine Or.inr ⟨h, ih _ ?_ (by omega)⟩
      intro h3
      apply h1
      have he : j = (j - d * 2 ^ k) + 2 ^ k * d := by
        rw [Nat.mul_comm (2 ^ k) d]; omega
      rw [he, Nat.add_mul_mod_self_right]
      exact h3

theorem svg_complete (N : Nat) : ∀ (ds : List Nat) (j : Nat), 2 ≤ j → j < N →
    (∀ d ∈ ds, 1 ≤ d ∧ (j % d ≠ 0 ∨ j = d)) → (svg N ds).testBit j = true := by
  intro ds
  induction ds with
  | nil =>
    intro j h1 h2 _
    simp only [svg, Nat.testBit_shiftLeft, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one,
      Bool.and_eq_true, decide_eq_true_eq]
    omega
  | cons a ds ih =>
    intro j h1 h2 h3
    simp only [svg, Nat.testBit_and, Nat.testBit_or, Nat.testBit_two_pow, Bool.and_eq_true,
      Bool.or_eq_true, decide_eq_true_eq]
    refine ⟨?_, ih j h1 h2 (fun d hd => h3 d (List.mem_cons_of_mem _ hd))⟩
    obtain ⟨ha1, ha2⟩ := h3 a List.mem_cons_self
    rcases ha2 with ha2 | ha2
    · left
      apply tl_complete a ha1 _ j ha2
      have e1 : N < a * (N / a + 1) := by
        have := Nat.div_add_mod N a
        have := Nat.mod_lt N (show a > 0 by omega)
        rw [Nat.mul_add, Nat.mul_one]; omega
      have e2 : N / a + 1 ≤ 2 ^ (Nat.log2 (N / a) + 1) := Nat.lt_log2_self
      have e3 : a * (N / a + 1) ≤ a * 2 ^ (Nat.log2 (N / a) + 1) := Nat.mul_le_mul_left a e2
      omega
    · right; exact ha2.symm

theorem svg_exact (B N x : Nat) (hN : N ≤ B * B) (hx : x < N) :
    (svg N (List.range' 2 (B - 2))).testBit x = true ↔ PP x := by
  constructor
  · intro h; exact (svg_pp B N x hN h).1
  · intro h
    apply svg_complete N _ x h.1 hx
    intro d hd
    have hd' := List.mem_range'_1.mp hd
    refine ⟨by omega, ?_⟩
    by_cases hm : x % d = 0
    · right
      have hdv : d ∣ x := Nat.dvd_of_mod_eq_zero hm
      have hle : d ≤ x := Nat.le_of_dvd (by have := h.1; omega) hdv
      rcases Nat.lt_or_ge d x with hl | hl
      · exact absurd hdv (h.2 d (by omega) hl)
      · omega
    · left; exact hm

end K3G
namespace K3T

def cntB (X : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => cntB X n + (if X.testBit n = true then 1 else 0)

theorem gap_clear (X x L : Nat) (h : (X >>> x) % 2 ^ L = 0) :
    ∀ i, i < L → X.testBit (x + i) = false := by
  intro i hi
  have := Nat.zero_testBit i
  rw [← h, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, decide_eq_true hi,
    Bool.true_and] at this
  exact this

theorem cnt_gap (X x : Nat) : ∀ L, (∀ i, i < L → X.testBit (x + i) = false) →
    cntB X (x + L) = cntB X x := by
  intro L
  induction L with
  | zero => intro _; rfl
  | succ L ih =>
    intro h
    show cntB X (x + L) + (if X.testBit (x + L) = true then 1 else 0) = cntB X x
    rw [h L (by omega), ih (fun i hi => h i (by omega))]
    simp

def tg (TT w i : Nat) : Nat := TT / 2 ^ (w * i) % 2 ^ w

def wk (X TT w : Nat) : Nat → Nat → Bool
  | _, 0 => true
  | j, c + 1 => X.testBit (tg TT w j) && Nat.blt (tg TT w j) (tg TT w (j + 1)) &&
      Nat.beq ((X >>> (tg TT w j + 1)) % 2 ^ (tg TT w (j + 1) - tg TT w j - 1)) 0 &&
      wk X TT w (j + 1) c

theorem wk_sound (X TT w : Nat) : ∀ c j, wk X TT w j c = true → cntB X (tg TT w j) = j →
    ∀ i, i ≤ c → cntB X (tg TT w (j + i)) = j + i ∧ (i < c → X.testBit (tg TT w (j + i)) = true) := by
  intro c
  induction c with
  | zero =>
    intro j _ h0 i hi
    have : i = 0 := by omega
    subst this
    exact ⟨h0, fun h => absurd h (by omega)⟩
  | succ c ih =>
    intro j h h0 i hi
    simp only [wk, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at h
    obtain ⟨⟨⟨hb, hlt⟩, hg⟩, hrest⟩ := h
    have hc := gap_clear X _ _ hg
    have h1 : cntB X (tg TT w (j + 1)) = j + 1 := by
      have e : tg TT w (j + 1) = (tg TT w j + 1) + (tg TT w (j + 1) - tg TT w j - 1) := by omega
      rw [e, cnt_gap X _ _ hc]
      show cntB X (tg TT w j) + (if X.testBit (tg TT w j) = true then 1 else 0) = j + 1
      rw [h0, if_pos hb]
    rcases Nat.eq_zero_or_pos i with hi0 | hi0
    · subst hi0
      exact ⟨h0, fun _ => hb⟩
    · have := ih (j + 1) hrest h1 (i - 1) (by omega)
      have e2 : j + 1 + (i - 1) = j + i := by omega
      rw [e2] at this
      exact ⟨this.1, fun h => this.2 (by omega)⟩

theorem cnt_zero (X L : Nat) (h : X % 2 ^ L = 0) : cntB X L = 0 := by
  have hc : ∀ i, i < L → X.testBit (0 + i) = false := by
    have := gap_clear X 0 L (by rw [Nat.shiftRight_zero]; exact h)
    exact this
  have := cnt_gap X 0 L hc
  rw [Nat.zero_add] at this
  rw [this]; rfl

end K3T

namespace K3A134143
open K3G K3T

def P : Nat := svg (2 ^ 18) (List.range' 2 (512 - 2))

def X : Nat := P &&& (P >>> 2)

def TT : Nat := 0x2c729b1c2ec6f9b1a06c66fb186ec5fdb168ec567b13eec4d1b1256c435b0f6ec3cfb0d16c309b08f6c20db04eec03fb003ebfd3afd9ebf1fafbbebeb9af9aebe05af79ebdc9af61ebd7baf2d6baf3aeb6eba81ae80eb9a9ae5feb937ae41eb8adae14eb847adeaeb793addd6b6dfadabeb661ad836b517ad0e6b373acc66b2a7aca56b289ac91eb1e1ac756b1a5ac5eeb14bac486b0c7ac07eafd7abeceaf95abddeaf59abd06aea5aba36ae0fab47eabe7aaf6eab8daad46aaa9aa7a6a983aa3e6a8b1a9ff6a7dfa9f06a6d1a9ab6a665a95d6a52da93aea497a9216a3dda8796a197a8616a0b9a82269ef1a7a5e9e13a772e9d89a73ce9c9fa72669c45a709e9b07a68a69981a65be9873a5e869717a5b6e9567a54669501a51ae942fa4f0e92b5a4a5e9201a3ed68f61a3b168e11a36ae8d8da358e8ccda31b68bbfa2ee68b7da2d4e8b0ba2b2689cda26768757a1d2e8745a1b4e86afa16fe84b7a121e83e5a0c36825fa09368199a061e8133a025e808ba004e7e999f9467deb9f5867d379f3d67ccb9f26e7c059eef67adf9e95679ef9e2c678819e15e77eb9df3677c19dd9e77199dace763b9d31e746d9cfbe73c59ce26737d9cdae72e19c56e714f9c47e70e99c1f6702f9bfe66fb79be366f519bcce6e739b75e6dbf9b09e6c1b9aa566a179a6f668eb9a12667e399f16677799bce66a5999766657998b66621995e6650d9938e647d99016634b98c0e62619890e619b983ce60d598326604597eee5f9197bd65e41977265cf79728e5c2b96fee5bdd96f2e5aa59698e5a45968b659df9656e59379647e57b195e96573f95ad655ef955ae55419541654f3950fe541594f4e538b94de653619484651e79476e519f94606515d9449e50d9940de4f5393ca64ec993a064e099377e4dcd936be4d61933be4c3b92da64b1b92b364ac19292649d192656494d9238648cf921ee48399206e480f91fc647a991c0646a7919de466b9190645c3915ee452d913c644d3912ee43f590d3642e790ade425d9035e3ff98fc6e3f098fb063e558f8ae3dcb8f3e63c578ef363b798ea263a658e9663a2f8e82e395d8e4e6390f8e306388b8e19e366f8d7de349b8d17e34178cc9e33218cb1e32078c75e31238c33e308d8be762f078ba0e2e178b70e2da58b5a62d0f8b3f62b4d8ac462a878a86e29c78a62e296d8a31628b989e96277b8996e26438989625d7896e625898954e250589206232588afe218d8851620c18819e202587efe1f71878b61d49873461ca18720e1bff86f0e1b5d86ad61a8b861ee179d85dfe171f85bd6169b859ae162f8581615f38572615998548614cd84e0e132984b9e12278477e11af844ae11258441e10dd842ce1071840a60f6983c260eb5838660dbf833fe0ce18330e0c9382f1e0b5b82ace0a4d827fe09a58239608c782276075381be6069981a360663816be0555813a603cf80d8e033380bf602c1809fe0237806560177802c600277ff05ff197f965fe477f8edfd697f4fdfcd37f25dfb7d7e9a5fa5d7e8cdf9f77e765f9797e41df8c57e17df7d57df25f7ab7dcfdf6eb7da45f6257d81df59b7d54df4ed7d325f46f7cd25f2dd7cafdf2777c4e5f10f7c3c5f0677c0ddef897ba4dee1b7b44dec3b7af9debc97ad75eac77a90de9237a2f5e83379fade76d79d85e67d7982de5bd796c5e58d7955de51579365e35378af5e29f7898de1f177fcddf7577c6ddef177b95de857787dde1377745dd5f77565dd237730ddcb7772addc5d76eeddb1f76c1ddae97697dda1776815d95176395d8bb761b5d85575e85d77175435d4ef752b5d471750a5d3db74e4dd38774da5d2fd749e5d201747edd159744edd12f741d5d00f73d6dce897379dcdc373665cce573365cc797313dcc3172f15cba772dc5cb2372be5ca7b72945c9f77271dc931722fdc83571f3dc73971ccdc5dd7160dc50b7136dc4bd71295c49371115c43970e45c30d70a85c27770995c1cf7052dc06d70005bfe36ff45bfa76f855bd796f1c5bc5f6f0d5bbd56ee05bae56eb35baaf6e84dba076e7edb9b96e63db97d6e45db8756df65b7bb6dba5b6d16da85b6776d70db4fd6d34db4a36d1cdb3836ca95b27b6c83db1b56c525b11f6c38db0896bf9dafa56be35aef16b45dad116b415ac5d6b0cdabcd6ae75ab8b6aa3daa716a94da99f6a64da9516a3dda8a369f45a7ad69d65a6ff69a7da64b697ada53d69315a3f36896da23d68745a16b68475a0ff68295a07b680b59fd367d3d9f2567ba59ecb67a259e2f6749d9c3766e3d9b2366c2d9991665859937663a598656605d97bd65dd5972765b4d9697658dd962b6587d95a16560d93fd64f7d937964acd929b6484591ff645a5911564185900763e6d8f6b63cd58ed563af58eab639bd8dcd635cd8c9b631f58b9f62d5d8b2762bf58af7626fd88c362295882762025873761a558587615ed84c76104d83b960d05833b609bd825d609458233607dd81a96065d814f604058053600457ff95fb657e435f8dd7e315f7ed7d715f51d7d295f42d7cdb5f18d7c575f0557b915ee157ae95e8d57a1d5e785794b5e12577dd5decd76f35db5576395d8b574d15cffd73d55cdbd72e55c9fd71b95c57d714d5c50570e75c2f5708d5c18d6fc75be756f375bb5d6ebf5b9c56e415b8156d755b4cd6d275b1856c435b0dd6bcb5ac756abd5a9d56a095a7f569df5a65d692b5a3bd68dd5a0ed681159cfd66a3596cd65415939d640f5900d63f758f6563c758b156235587e5619f5851561215840d605557f5d5fa157ca55edb579155e39577f55dd9576bd5bed56bc55aeb56b7d5a555687d5a0d5665559115630d57c155e5d56a755965564d5588d5605557cd55d55534d54b55522d546d5513d53e354e3d52635480d51615453d51135417d500b53ead4f4553ce54ea3539cd4dcb536cd4d715354d4ccf5318d4bf152e154b7952d254a95528a549a5525ed495d523f548d35216d470551add46695171d458b5150d451f5144d43c950ded434550c9d4321509fd42615089541ad504a540db501d54057500cd40094ffad3f254fbbd3e8f4f76d3d814f4b53c974f2453c794f0353bbf4ee253b6b4eca53b1d4ebcd3a694e95d3a3f4e59d394f4e44d387d4e07537e14df0d37514dd2d370f4db1d36254d5f5352f4d20534274ceed32e94cb2d32ad4c995316f4c4e52f8f4bddd2eed4bac52ea54b9a52dd34b7352db54b2852c474b0752b694abf52a854a93d29e34a5f5292f4a38528d549eed276149c4d2689499f525c94967d25034901d23e948f75237148c2d22ab48a3521d9486bd2173481dd1fcf47e1d1e91475951d4d472951bdf46f1d1b13469351a3b4688d1a1d4679d19a54666518c7461fd181f45df5172f45bcd16db45aad169f4597515554550d15254541d14dd452e513db44ead135744ce512eb448dd1225447ed11e9445c511294438510c344205106943de50f7343c650e894391d0e1d436950d214343d0cd34319d0b8942d7d0ab7429bd0a0f4256d08ad41fe5076341d4506c741a45068b419cd06434160d0523412f5040940cdd023b406f50187404b500c1402d500a3400ad00013ffbcffa73fbccfe933f92cfe033f65cfd6d3f434fc953f104fbc33ecb4fabb3ea5cf95f3e324f89f3e1bcf8633deecf79d3dd3cf6dd3d8d4f60b3d814f5f93d73cf3593cbb4f2bd3cac4f21b3c1dcf01d3bf0cef933bb7cedf53b78cedd73b564ecf33b39ceb613ac1ceac53aae4e9153a3ace84f3a0c4e81939f74e75339d1ce6ab39a34e6813986ce5a3393a4e4533911ce41738ffce37538ce4e32738bf4e22b386fce0d5382dce00337fc4dfb537e14df6737964de4d378ecdde73761cdd153734cdcb537274dbcb36eb4db8f36c8cdae7369ecda5d36824d96d3653cd9433623cd8293608cd7b135c24d68535594d5353542cd4e13524cd48134becd28934754d1693455cd12d3407cd01333fbccfb333e6ccf5f33a94ce7b33794cd3d33224cc4132f54cb6332c0cca9d329ccca373281cc917323b4c8db3224cc88d3209cc7fd31eecc77331c64c6cb3167cc5753146cc45530f44c38330d94c34730c44c2ff309ecc24b3080cc18b305e4c101303bcc0d7302ccc07d300bcc0112ff84bf872fd74bee52fb64beb52fa2cbe5b2f894be072f66cbd5f2f45cbcb72efdcbabf2ea84ba7d2e97cba532e8a4b9392e46cb8f72e0acb7d12dbb4b6e12dac4b6572d7f4b5672d434b4e32d2fcb4652d02cb3e12cbf4b2132c474b1052c1ecb0512c0fcaee32ba6cae4d2b7ccad5d2b3dcaceb2b2a4ac612b0dcabfb2aee4ab712ac2cab052aa04aa572a8e4aa152a614a9372a0a4a79329d5ca6cd29a44a64929774a5a7294a4a4ed2930ca45729084a3fd28f94a37928c7ca289288bca1c3286aca10f283c4a0d9282d49f8f27be49ebd279449deb2735c9cbf271949b9f26e4c9a552672c99ad2651c993b263e4988126024975b25cdc970d25bec96d125a9c963b258bc95b725574946724ecc939524cec92d524b0c92ab247c491d9246ec914f2426c90412408c8fb723eac8eaf239cc8df52342c8cab230e48bfd22f648b9122c1c8acb22acc8a772273c8909223ac88912207c881921f14875921c7486cf21b0c86a5218fc85fd2174c85a3215b4854f213bc84232104483e720f54835120cfc83332090c82312081c819b205f4812f2032480ab20234803f200847fcd1fd847f311fc4c7eb91fa6c7e711f9047e291f6f47d8d1f5d47d391f46c7c671f0647bef1efa47b351ec5c7a9f1e95c7a0f1e73479af1e64479671e25478831e1dc775d1dc6c77031dad4763d1d6e475891d4ec74b71d0fc73e51cdfc72d71cb2c72171c724715d1c13c6ff51bf2c6f9b1be0c6ef91baf46e931b9d46e151b7346dc11b4946d0d1b23c6c651b1646c291aef46b931ae1c6b571ac3c6a911a99c69e31a6cc69471a42c68ff1a3b468691a15c684b1a0e4669519a2465ff19634654b193dc64c71900463e918df4634118b6c62d51894461c718644615517d8c5f33179cc5e2b175945d17172f45c87171d45c4b170245bf116d245afb16a845a11167fc59f3166c4594b1634c58a9161b4585b160ac580d15f44575f15c1456ff15a34565d1592c56151553c54e91523c546b1517c5453150d4541114fcc538114d1452c71490c52191484c51f51468451471448c510b143b4509f14114501b13ff44fd913e144f0713acc4e351385c4df9136c44d811349c4cf1131544c0d12f8c4bdd12ecc4b0b12bb44ac312a1c49e51277c486b12164478711dbc474b11b4c46c711a2c467f119e44643118944601117d445ad115f445531144444f9112f444ab11144440910fac438b10cdc432510a0c42531081441bd104cc4109103dc40430ffa43f650fcec3f0b0fb0c3ebd0f98c3e0f0f5e43d730f47c3d190f3743bff0ef843bb70ee943b210e84c39230e3fc38e10e354386f0e0cc37f10dea437010dae436ad0d9ac364d0d8d436050d6f435990d634357b0d5bc34550d06433a10cb3c32c90c9d432150c50c30fb0c1642fdb0bf3c2f810bd2c2f270bc242ec10ba8c2e370b8042dc50b6cc2d1d0b3842c570ae8c2b970adb42b3d0acc42ab90aa242a6b0a75429210a40c28d90a2ec285b0a0f4281f09e6c276b09d4c273509c5c26c909a042627097dc25cd0967424f50937424d70932c247d09104241708d44233308c9c230908a742285089cc21b3086542159083b420c30818c20270806c1f9707d241f0d07b141e4d076941d87075ec1d3f074841cb50728c1c8b070ac1bd706cbc1b2306b541aab06a1c1a7b069a41a2d068841a03066a41997064c418d70626c187d060d417f305f2416f705bac16d9059b416190584c16070563c157d055941541054a4149f051bc13eb04e74139104d9c134304afc12b3049c412290487411c30469411810451410f1042bc10a3042441085041e4103d0407c0ffb03f440fb303e840f5903d340f0b03bb40eb70395c0dfd037940dd30371c0d8b036140d3d034ac0d1f034040ce3032e40cb30317c0c2f02edc0b9902bc40ae502aa40a97029fc0a610287c09f50253409230241408db022f4085d02144083f0209c082101fac07cd01e74078b01d54074f01bec06b901a8406830194c06470173c05c9016ac05930149c05150142404fd01334047f0110c042501064040700fec037100d64033b00cd4032900a4c0281009a40257008e402090073401af0068c015b004dc01190043400ef0038c00c5002fc00b3002540089001ac00650011c003b000a4001d00044000b000140003

def WT : Nat := 0xf9e13e68bf9a13e29af9617e48cf921fe40af8e1be307f863fe189f860fe10bf821fdf18f7673de98f6e77dd8af761fdd0af7223db89f606bda8df6a27da05f6617d134f620fd80ff5483d611f5457d29af4c5fd506f5223d38bf4c37d289f4a0fd18df3a7bd105f4233caabf3687cb26f0333cd96f363fc998f2a53cc04f2e0fca0df2a27ca03f222fc906f1e37c806f0c7bc691f1a23c40cf1617c505f1217c38df0c37c28cf0087c211f0653c103f002fc007efa63bf0eefa27be0bef623bd0def217bc05eee47ba8aeea23ba11ee623b88cee027b804ed493b61bed457b604ed27bb1a6ec2a3b11beca4bb308ec05bb20ceba8fb102eb87fb005e8f9fad9eeaabbae04eb463ac95eb22fac07ea29faa89ea077aa0cea61fa90aea24ba805e9e33a621e9847a39ee9637a509e9217a406e8e33a292e8837a202e861fa106e82239bb4e7a8f9e1de766f9e03e760b9c8ce5acf9c11e6c53999be646b96a2e643b9904e62379804e5c4793a4e5a0f951ae37039508e5227940be4e1b928ae4a1b918fe46339108e3e63900be3e278b21e363f8e06e362b8d05e320f8b12e2c378b09e207f8998e1c578810e221b8807e1e0f8704e1a2f829fe160f8489e0e47840ae0a3f801be082b8206e061f8105e023b7f8ddfc5f7e96dfa0f7a2edcd0b7c18ddca3789edee277b05dde5b7913de4337908de20b7806dde0f7596dda2b7606dd627731adce5b7408dcc3b7305db0cf718fdc6177103dc04b700bdbe1b663edba3769a4db0636b93dae3f623edae176b04d9e7b688fda6176889d9c4b670ed9c1f651dd94736603d9627650bd923f6217d8e1b6307d8a13620dd861b608bd82236004d6a9f5c1ad7a1b5e03d761f5d05d686f5a99d6c475a17d6a435a06d5e575908d5e375806d5e135705d583b541ed5637529cd3a8b5198d4e0f5291d48375207d4623510ad42134f8cd3a2b4f05d3a0f4e05d36233fd3d302f4b87d2e0f4b06d283f4a08d242f4907d22174524d1e3f4692d1a27458bcfb0b42a5d0e634391d0e134308d0a2b4206cf6933e23cfa7b400bcf07b3f11ce69b3e03cf61b3a96ce85b382bcee1b3633ce29f391ece097379bce2573807cde233711cda0b3593cd63b3490cd237338ccc27f3311cca333191cc62b2f13cc2173007cbc2b2f04cba5f2e07cb62f2d0ac9ea32c07cae172a8dcaa0f281eca61b2894c92832805c9c2b2705c982723a4c907b22a8c92572409c886f2308c7e93201ec806b2109c78871da3c7e431e0fc744b1e05c743b1d07c7227162fc6e1b11c5c66571a05c642f1906c602f178ac5e1f1706c5a131606c469b12a3c4c6b1396c4a570ab3c4a3b1208c4437108bc420b1005c3e1b0f06c382f0e08c363b0c8dc304708a2c2c4f0b0ec2a170a05c16930894c222b0792c1e270517c184f060ec16170506c105b030fc0c2b0303c0a1b020dc043f010ac024f000abfc26fe0dbfa1efd8bbf622fc8ebf216fc0fbee2efb09be26efa0ebe612f903bdc5af806bde2af707bda4ef416bd60ef506bd21ef405baae2f28dbc256f209bc62ef103bc216f00abba4eee8fbba2aee05bb62aed08bb226eb16ba866ea17baa2aea05ba622ddd6ba21ae805b9e2ee429b985ae0bab926edf37b80bae0a5b8e16e30ab8a32e196b806ee109b822ee008b7c2edf03b7a42dd8eb7036dd03b52f2db0db2b62db07b666ada0cb6616d907b5a8ed2aab584ad591b5a1ad603b543ed509b520ed38db484ad302b4832d18ab460ed103b4046cd1bb3c36ce0eb3a16ce0bb3622cd04b3236cc0ab2e1aca89b1e92ca0db247ac89db2216c70fb1e1ec708b1832c608b160ec505b122ac296b0272c302b083ac205b060ebbabb0226c00daf476be8faf44abe06af636bd03af02ebc06aee16bb0aaea16b797ad686b906ad86ab806adc2eb68fada32b2a7ad62eb509ad232b402acc5eb114ac63eb109ac616b086ac212aba7abe0eac9cab846ae0aab61aad04ab232ab18aa65aab0aaaa16aa04aa61aa820aa05aa793a9e12a706a9836a591a9436a118a9216a30da8e0ea303a882aa206a8612a109a7e569e96a7e169e13a78229d12a761a9d0da723e9c06a666e991ea6a469898a661a990aa603e980aa5e1a9707a46b69590a469a948da488a929ea4e0a9303a46529206a46268f95a42128f93a3e168f05a3a368e03a32468b96a286e8a96a227a8a12a264a898da24368892a189a8134a1c7281aaa1a16860aa1626848aa12168217a0e1a8097a005a7f96a061a8107a02167f169f0ba7c2a9fa4673c49f62a7b1a9c326789c9ee1a73359d0b279119e24679089ce9277119de1e768a9da0e76039c2b275059d05a74059ce26730f9c636720b9c612710c9bc62700d9bc3e6f0a9b8266d8c9b22e6c869b2126c079a08e66ac998aa6a0597f2a690899a7a680699e0a67149984e660598c7e650598e76639798e4a630398a36620d9805a5f959820a5d1697e125f0397a165e0796e5a5d0497222572596c46581b968524ec69663259039620a578e95e2e570695a16560595236540f9520e538f92f0653039445a520d93e6e5107942324e9b93e2a4f0693a3a4e05920be4d0393256492392e1a4b0992a2e4a099263e488a92212480391a3647068f4ce46069143e450691226430f90c263b2e9082a42079005a3e1b9020e400f8fe163f038fa2a3d928ceea3d088f22a3c038ee163b088ea2a3a078e612379a8e21a361f8d86e37118d65a31248d44235038d20e34058ce1232188c25a32078c4362d228be4630058ae7e2e8d89ec62d8f8b4422d0c8b20e2c07892ea2b068a28a29128a60a29038a22e278889e1222a589086249c89072250689246220d88e0e230688a162204886161da388216200687e161f0587a2a1c9d852f21a9b870361c0486e1e1b0d86836198f86626190386232171185c3a131d85642160585446150a84c4e140a84e0e129084a36120a83c621106842160f8b83e1a0e988385a0aa18344607a58321e0c088189a0b0382662071681e4e09058220a078e81e1607078145e051481436050981216030a80e1a030580a3e018c7fe6e010d7f861ff117fe31ff027e869fe0a7f041fc0c7f215f81b7ee0dfb067ea2dfa047e445f8917d859f8077de31f39b7da1df6057d235f5027d21df4087c091f2167c279ef9d7c43df10a7c045f0057be15ef087ac91ec9d7ae79e8237b22dec077ae0deb077aa31ea027a05de2b479e51e80679e35e70a7964de41679629e50978871e29878e0de31376acde1107862de10378235e00677479de9377a15de0377629dd0976c55dc0576e35db0676a1dd99676445d90875e69d52875c39d59a75a3dd49675635d50f75211d38574e09cf1f74071d2037444dd10873a59cf9173c2dcf0773821cd877360dcc157304dcc0472e15cb0572a19c81672449c79171e39c8057106dc70d71a11c60671611c48e71221c40870e15c09a70649c21170609bf186f865bf8a6fe19be126f831be046f61dbd0a6ee5dbc066ec45bb086d891ba0d6e065b90d6e231b8046de2db6876da09b5886d445b50e6d03db4096ce35b2986c65db18d6be4db08f6c229b0036be11ae0d6ba19ae046b621ad0d6ae45ac086ae21ab0a6aa19a5aa698a1a6a0682cda80c69c31a69569a51a60c69619a4876920da38f68e15a28e6884da09068619a1026820da006668f99f0a6781d9e03676319d16670359b8b66c419b0d65a999a046660d989066225980365491922664c7d960365659950664c49940564459930764a2d92036423d91056420d9009616f58e1563a318e03634218b916322d8c0762e118b06612b58a0a62061890562235880461e1d861561a1586126160d850461035811a60c3572d860a157f9860445810560215800a5fe1d7f0a5fa157d915f23d7d055f20d7c0d5ee257b025e84d75ae5e45977965da4178065de19759b5da11741f5d059750d5d22974045ce1973125ca0d708d5c61d70125c21d6f905be196f0c5b8556e0d5b6216d0a5ae516b8f5ae256b065aa1d68955a64569065a211680859e09670959a19658b59621631b58e59631758e19621658a3d6111584296105582155f8857e115e8d576455e085742d5d045702d5c0456c1d598f55e61598a56615588b54e75580655451570355435560655425540e55215540a54e1d53085466d520e546515105524bd500553e0d4f0653a454e05534454c1950cf94c1052e0d4a8b52835499152631471552219423351c35432751a19461051075449250a69440b50e19430450a5542085005940915023140094fe0d3e8b4fa213e064f61d3c8b4f2213c094ee0939914ea193a054e435379d4e05538124de3137074da2d36074d621350a4d03533104ce1d33064ca2930144c41d2f184c2292f914be312e8f4ba292d8d4a8892d054b01d28a649eb52b0c4aa1d2a0a4a625271b49e51269c49e3d27034926d260b4961525094920d209c48c45209748449208b48619210448219200647e291f0346e891924451091d0d472151b8e46e251b0445e75191145e5d190546229180d45a41170545a29160345451150744c69109f44a49119344a1d118a44621110b4421d0d9a43e1d0d1b43a3d0e0542c610b94432090b8e42e290b0741c5d0a0342615090942029080641c25060d41a14ef564104d050441219040440c31030440a0d02114061101064022900053fc34ff093fa14fe053f428fd053f038fc0a3e83cfb053d07cfa053e618f8883de34f80a3dc20f4163da1cf6053d634f19b3d218f4023ce34f3053c838f2083c620ec223c214f0053be18ee903ba10ee033b64ceb163b024eb8f3a080ea8d3a068e8963988ce8143a038e80939c34e70339a34e31e39628e51238e34e40638c20e01838a2ce20738618e10537e34e00837e0cde8d37830dd0d37618dd0336e3cdc0a36e18db0336258da0836054d90636034d69035e28d70735a0cd60435430d5043520cd40434e58d30334a2cd18d34430cf1833e48d00f33a38cf0a33a1cce0933608cc923322cca9e32e1cc99f32844ca0e32620c90f31c44c61231c20c70431a18c39a31438bbaf30e50c19730844c30430a0cbd9e30624bf9130218c0072fe10be0b2fa14be072e874b71f2f208bb0d2e658bb042da68ba0f2e624b80b2de1cb8032de0cb7052d634b6052d05cb5072c858b30d2ce18b3022ca14af172c230b0872aa7cb0052b844ad8f2ba18ae0529c98ab962a278ab1128ea8ab052aa14aa082a42ca69629e4ca79029e20a70629a08a6062943ca50529218a40728284a3022866ca20428248a08727c409f0e27e0c9f0727a0c9e02262609d0525c689c0326e20998d26a18990c26224990726210970e25e20970525834958925610912124e3c938c24e20930b24a189204246348f9422894900622a848f0823a088b96232448d0c232088b0c22e088b07224508a0522618890421e74881221e44858d21a1486032162485072102c840820c44830820a0c80112061480881f83c80081f4587f031fa107e031f64c7d071ec58752b1ee087a8d1dc7c79931e62077171e02c78031d83c758e1d62c76051d62075051d22872931ce1c73041ca3072071c62c710d1c20c70061bc1c6f031b63c6d101b6146d0c1b2346c051ae186b0519c586a051a614688d1a020641819e1467051983066081942c640b19218631118c38628518a0862031842c610718218600f17e145f0317a145e0a174185d04172385c0516e1c5b0a16a1855a11661c590315e48578b15e1c570815058558f1561455031521c540514e28530414060518d13c58508d1420c482213e184d0b13a0c4e041361c4d03132144b8a12e104b09128304a0712614490812028480611a44470311a10460a1122445021120c438b10e1042871081c40161062c408d0f85c3d940fe0c3f060f6343c930f60c3c8b0f2203c030dc583b050e6343a070e430378a0e20c38040de0c37030da1c36050d22835060d21434040ce2033030c63032050c4302f900b64c2f860be102f030ba1c2e020b6202d040b20c2c050ae142b060aa0828930a23c288c0a214278d09e0c270709a10219a09614248a09218231108e18230508a182205084282103082101f8507e081d8c07a14179a076101c87072081b8c066341a0906a1419870660c178d06208180505a30170a05a1016030560c13100502c140704e14130304a1012030462c100704214100203e0c0f0c03a100d86036100d05030280c0702e140b0302a20088a02614090302214080301e14070201a0c06050160c050501208040500e0c030400a0c0203006080102

theorem WK : wk X TT 18 0 2000 = true := by decide +kernel

theorem base : X % 2 ^ 3 = 0 ∧ tg TT 18 0 = 3 := by decide +kernel

theorem tab (i : Nat) (hi : i ≤ 2000) : cntB X (tg TT 18 i) = i ∧ (i < 2000 → X.testBit (tg TT 18 i) = true) := by
  have h0 : cntB X (tg TT 18 0) = 0 := by rw [base.2]; exact cnt_zero X 3 base.1
  have := wk_sound X TT 18 2000 0 WK h0 i hi
  rw [Nat.zero_add] at this
  exact this

theorem X_bit (x : Nat) : X.testBit x = true ↔ (PP x ∧ PP (x + 2)) ∧ x + 2 < 2 ^ 18 := by
  rw [X, Nat.testBit_and, Nat.testBit_shiftRight, Bool.and_eq_true]
  constructor
  · intro h
    have a := svg_pp 512 (2 ^ 18) x (by decide) h.1
    have b := svg_pp 512 (2 ^ 18) (2 + x) (by decide) h.2
    rw [Nat.add_comm] at b
    exact ⟨⟨a.1, b.1⟩, b.2⟩
  · intro h
    refine ⟨(svg_exact 512 (2 ^ 18) x (by decide) (by omega)).mpr h.1.1, ?_⟩
    rw [Nat.add_comm]
    exact (svg_exact 512 (2 ^ 18) (x + 2) (by decide) h.2).mpr h.1.2

def leaf (n : Nat) : Bool :=
  Nat.blt 2000 n ||
  (Nat.ble 1 (tg WT 18 (n - 3) % 128) && Nat.ble (tg WT 18 (n - 3) % 128) (tg WT 18 (n - 3) / 128) &&
    Nat.blt (tg WT 18 (n - 3) / 128) n &&
    Nat.beq (tg TT 18 (tg WT 18 (n - 3) % 128 - 1) + tg TT 18 (tg WT 18 (n - 3) / 128 - 1) + 1)
      (tg TT 18 (n - 1)))

theorem leaf_sound (n : Nat) (h2 : n ≤ 2000) (h : leaf n = true) :
    ∃ i j : Nat, 1 ≤ i ∧ i ≤ j ∧ j < n ∧ tg TT 18 (i - 1) + tg TT 18 (j - 1) + 1 = tg TT 18 (n - 1) := by
  have e1 : Nat.blt 2000 n = false := by
    cases hb : Nat.blt 2000 n
    · rfl
    · rw [Nat.blt_eq] at hb; omega
  rw [leaf, e1, Bool.false_or] at h
  simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, Nat.beq_eq] at h
  obtain ⟨⟨⟨h1, h3⟩, h4⟩, h5⟩ := h
  exact ⟨_, _, h1, h3, h4, h5⟩

def chkT (d : Nat) : Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Bool) leaf (fun d ih x => ih x && ih (x + 2 ^ d)) d

theorem chkT_sound : ∀ d x, chkT d x = true → ∀ n, x ≤ n → n < x + 2 ^ d → leaf n = true := by
  intro d
  induction d with
  | zero =>
    intro x h n h1 h2
    have : n = x := by rw [Nat.pow_zero] at h2; omega
    subst this; exact h
  | succ d ih =>
    intro x h n h1 h2
    have h' : (chkT d x && chkT d (x + 2 ^ d)) = true := h
    rw [Bool.and_eq_true] at h'
    rw [Nat.pow_succ] at h2
    rcases Nat.lt_or_ge n (x + 2 ^ d) with h3 | h3
    · exact ih x h'.1 n h1 h3
    · exact ih _ h'.2 n h3 (by omega)

theorem C : chkT 11 3 = true := by decide +kernel

theorem main_core (n : Nat) (h1 : 3 ≤ n) (h2 : n ≤ 2000) :
    ∃ i j : Nat, 1 ≤ i ∧ i ≤ j ∧ j < n ∧ tg TT 18 (i - 1) + tg TT 18 (j - 1) + 1 = tg TT 18 (n - 1) :=
  leaf_sound n h2 (chkT_sound 11 3 C n h1 (by omega))

end K3A134143

namespace K3A134143W
open K3A134143

theorem toPrime {x : ℕ} (h : K3G.PP x) : x.Prime := Nat.prime_def_lt'.mpr h

theorem bit_iff (x : ℕ) (hx : x + 2 < 2 ^ 18) :
    X.testBit x = true ↔ (x.Prime ∧ (x + 2).Prime) := by
  rw [X_bit]
  constructor
  · intro h
    exact ⟨toPrime h.1.1, toPrime h.1.2⟩
  · intro h
    exact ⟨⟨Nat.prime_def_lt'.mp h.1, Nat.prime_def_lt'.mp h.2⟩, hx⟩

theorem count_eq : ∀ n, n + 2 ≤ 2 ^ 18 →
    Nat.count (fun p : ℕ => p.Prime ∧ (p + 2).Prime) n = K3T.cntB X n := by
  intro n
  induction n with
  | zero => intro _; rw [Nat.count_zero]; rfl
  | succ n ih =>
    intro hn
    rw [Nat.count_succ, ih (by omega)]
    show _ = K3T.cntB X n + (if X.testBit n = true then 1 else 0)
    by_cases h : X.testBit n = true
    · have hp : n.Prime ∧ (n + 2).Prime := (bit_iff n (by omega)).mp h
      rw [if_pos hp, if_pos h]
    · have hp : ¬ (n.Prime ∧ (n + 2).Prime) := fun hp => h ((bit_iff n (by omega)).mpr hp)
      rw [if_neg hp, if_neg h]

theorem nth_eq (i : ℕ) (hi : i < 2000) :
    Nat.nth (fun p : ℕ => p.Prime ∧ (p + 2).Prime) i = K3T.tg TT 18 i := by
  obtain ⟨h1, h2⟩ := tab i (by omega)
  have hb := (X_bit _).mp (h2 hi)
  have := Nat.nth_count (p := fun p : ℕ => p.Prime ∧ (p + 2).Prime) (n := K3T.tg TT 18 i)
    ⟨toPrime hb.1.1, toPrime hb.1.2⟩
  rw [count_eq _ (by omega), h1] at this
  exact this

theorem tps (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k ≤ 2000) :
    OMA.S_oeis_a134143.twinPrimeSum k = 2 * K3T.tg TT 18 (k - 1) + 2 := by
  show Nat.nth (fun p : ℕ => p.Prime ∧ (p + 2).Prime) (k - 1) +
    (Nat.nth (fun p : ℕ => p.Prime ∧ (p + 2).Prime) (k - 1) + 2) = _
  rw [nth_eq (k - 1) (by omega)]
  omega

end K3A134143W

theorem OMA.solution : OMA.R_oeis_a134143_R1.H1 := by
  unfold OMA.R_oeis_a134143_R1.H1
  intro n h1 h2
  obtain ⟨i, j, a1, a2, a3, a4⟩ := K3A134143.main_core n h1 h2
  have e : OMA.S_oeis_a134143.twinPrimeSum i + OMA.S_oeis_a134143.twinPrimeSum j =
      OMA.S_oeis_a134143.twinPrimeSum n := by
    rw [K3A134143W.tps i a1 (by omega), K3A134143W.tps j (by omega) (by omega),
      K3A134143W.tps n (by omega) h2]
    omega
  have hi : i ∈ Finset.Ico 1 n := Finset.mem_Ico.mpr ⟨a1, by omega⟩
  have hj : j ∈ Finset.Ico 1 n := Finset.mem_Ico.mpr ⟨by omega, a3⟩
  have hij : (i, j) ∈ Finset.Ico 1 n ×ˢ Finset.Ico 1 n := Finset.mem_product.mpr ⟨hi, hj⟩
  dsimp only [OMA.S_oeis_a134143.countRepresentations]
  first
  | exact Finset.card_pos.mpr ⟨(i, j), Finset.mem_filter.mpr ⟨hij, a2, e⟩⟩
  | (apply Finset.card_pos.mpr; exact ⟨(i, j), by simp only [Finset.mem_filter]; exact ⟨hij, a2, e⟩⟩)
  | (apply Finset.card_pos.mpr; exact ⟨(i, j), by simp [Finset.mem_filter, hij, a2, e]⟩)
