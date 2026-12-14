import OMAReductions.R_OeisA109909_conjecture_R1_H2_R1

/-! Verified small prime witnesses for A109909. The project split is due to
@git-xuan. @follperson and OpenAI Codex supplied this independently checked
finite certificate. The initial split through 2000 was supplied by @sanjog-p. OEIS records earlier verification of existence without
this restriction on the witness k. -/

namespace ShortPrimeWitness
def consecutive (P : ℕ → Bool) (a : ℕ) : ℕ → Bool
  | 0 => true
  | m+1 => P (a+m) && consecutive P a m

theorem consecutive_sound {P : ℕ → Bool} {a m : ℕ}
    (h : consecutive P a m = true) {i : ℕ} (hi : i < m) : P (a+i) = true := by
  induction m with
  | zero => omega
  | succ m ih =>
    simp only [consecutive, Bool.and_eq_true] at h
    by_cases he : i = m
    · simpa only [he] using h.1
    · exact ih h.2 (by omega)

/-- A candidate below 7001² is prime if it has no common factor with a number
divisible by every possible trial divisor. -/
def primeCheck (multiple p : ℕ) : Bool :=
  2 ≤ p && p < 7001*7001 && Nat.gcd p multiple == 1

theorem prime_of_check {multiple p : ℕ}
    (cover : ∀ d : ℕ, 2 ≤ d → d ≤ 7000 → d ∣ multiple)
    (h : primeCheck multiple p = true) : p.Prime := by
  simp only [primeCheck, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  apply Nat.prime_def_le_sqrt.mpr
  refine ⟨h.1.1, ?_⟩
  intro d hd hds hdvd
  have hs : p.sqrt < 7001 := Nat.sqrt_lt.mpr h.1.2
  have hm := Nat.dvd_gcd hdvd (cover d hd (by omega))
  rw [h.2] at hm
  have := Nat.dvd_one.mp hm
  omega

def checkPair (multiple n k : ℕ) : Bool :=
  1 ≤ k && k ≤ 276 && primeCheck multiple (k*(n-k)-1)

/-- Look for a successful index in ascending order, stopping at the first one. -/
def searchUp (multiple n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | m+1, k => checkPair multiple n k || searchUp multiple n m (k+1)

theorem searchUp_sound {multiple n fuel k : ℕ} (h : searchUp multiple n fuel k) :
    ∃ j, checkPair multiple n j = true := by
  induction fuel generalizing k with
  | zero => simp [searchUp] at h
  | succ fuel ih =>
    simp only [searchUp, Bool.or_eq_true] at h
    rcases h with hj | ht
    · exact ⟨k,hj⟩
    · exact ih ht



/-- The least common multiple of the integers from 1 to 7000. Only the
divisibilities, verified below, are used in the proof. -/
def wheel : ℕ := 0xa47399bf58fbbfc6382ca154e3e3eee980075329e4b4647cbbb2906f5273dd22e34dbcf952adcd377cf6ee618d93ab532dc1f8b5be644c0320a2ec41d96df45cc8ceb4a8810135dedc4601d148d01685d7c055abca61f8c81080d84417d90866fe4269daf531942e0a74b4a73c4ce25e9f9cf73efe9d9b4f8b519f3cf620b1de35b3faec37acd35b02e9e0281fec50e6cca6b8ada0feba8c4a9a0e0f0273a7b489c914ceb76c5830136fcf384b203e982987ae8059c951638d026e51fe5d4073538b8a01d896cbae00733e95435d631428c107419038c19bda607ce5350dd42e81f8be07674d0cc95fd6dc2a29502f3d43a9b12583dbb8a4af08623e701e37d36a8292cc79adfeba47d09d20d39823c86f1f2c018247249d54e30aece9f7775644e928e71489914f4c145a0c771ce77cd60ae48ccb0b941d9448a133879279e6ce3152196c0ac241f14f2bef5bce4c4be60811ca47535c937acdca28857518dad1294704f4a2bce5d6ca5e8dce9e1f4ff8c8964e3648b64c4af4d865529ad7556492d27c898dec9c73f4377ce9d1229e169ab2c3f63abbfca53e82845bb1618149d069c209f1de20e8f0e2bf94c93aa8e53f7fb85350018669ca151559e4805cc32e1bb0afa2f5b97223018ff5009849d3034a3d87a09a9738b326a2f3fa3b2817c7297d38cfbad47516f3ec81b71c327d7841c5a322fd3b9770cb33a962b68b1219a04095c510bec2737a5098ec00c54ed89c7d11a81d54e3b7730ec6fd87a24005762fd15b72b8de09daf77cc40538211a3bca641b31f1a97b24971eb2968ed1b3a576d1fd8d8a0572677833019d4d59450c060be6f16be3c57258e9c8e0df3abbdb6e63c5c22047548bc87f097d529da141864e2331681d0a9982d0c16f204c8688c18817ec462416a94a53efe4e8496614dcc55e6eedd4eb528ee65df761f82a479780cd0b767c600f103f80c091ce761d76e9097072a0c4a58b8ff318ed14115cdd695969455de6b103238c955bf37df6d777c7138ce3a1e3d098e71401469c456f9d0b43041f53adf68376898845b7482f5aedc333adc02a451652b9d0fb4fe38bc8913ca3e3abafae45a00eb44e6cab36305435bdd8e6b2ba27ed4cb312d0e892a901a84b6ea9499a3a9b170fe67a49090013abf2419b612b32411939438a915edb60fd73bd72075491486aea39b7e028f68b58afda7e487f6a49feb56d188dde71353221a7a00a6b58616ec4cb54cf1b3214ceada035a575a42b39d4557efdfe4178e5d80862edbec115f3f7d617564db0b16559f700aeffdb6ac65e634a4f17a24f5b05ee55702a77134b19001ae065e1a4cc5b3d70c60abaef17a852ce31731e1d52477b4203bdfafff7d2727cf26f34bcef7deeb26e021c0dd3765478c07c4309a7cc53c9c1c2ce6258e0de96fa1d79a707c9d5fe6b3cb4ee65184aaa4cb780adb7cbf076ccd32e26a2ec328e97ba8f249282e8872d43fe4042ecb97b18b204de9be59d2fabd5071b0975f0b48764b73b4a7553daa89e668822c6dbe4c0da93429d903de70e7fde4667791ef6d888fbc9507c6ec2706ada376406482d9eb2ffbdb25d3495afc4e0befb5501ce2106a44d4fc55af6015236ddf97ebf365c069b8dec7db73f70cdda33fb440f6c3afe29a01996b24aebe456d055094da9b4fcb60aa33a7602abcb2857fd8505c87b93293a1e3749ab8c6adea2c20827180cdaab4bfbdcd13099f742dbc5a444ee0cb6085a89d1cf8a778f05b82c83b44b6e078b44b9793e8dd9bfd75514705989000

set_option maxRecDepth 16000 in
theorem all_dvd_wheel {d : ℕ} (hd : 2 ≤ d) (hle : d ≤ 7000) : d ∣ wheel := by
  have all : consecutive (fun x => wheel % x == 0) 2 6999 = true := by decide +kernel
  have one := consecutive_sound all (i := d-2) (by omega)
  rw [show 2+(d-2)=d by omega] at one
  exact Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp one)

/-- The bounded search for a witness at index n. -/
def passes (n : ℕ) : Bool := searchUp wheel n 276 1

def GoodOn (lo hi : ℕ) : Prop :=
  ∀ n : ℕ, lo ≤ n → n < hi → ∃ k ∈ Finset.Icc 1 276, Nat.Prime (k*(n-k)-1)

theorem window {lo width : ℕ} (h : consecutive passes lo width = true) :
    GoodOn lo (lo+width) := by
  intro n hlo hhi
  have hit := consecutive_sound h (i := n-lo) (by omega)
  rw [show lo+(n-lo)=n by omega] at hit
  obtain ⟨k,hk⟩ := searchUp_sound hit
  simp only [checkPair, Bool.and_eq_true, decide_eq_true_eq] at hk
  exact ⟨k, Finset.mem_Icc.mpr hk.1, prime_of_check (fun _ => all_dvd_wheel) hk.2⟩

theorem join {a b c : ℕ} (left : GoodOn a b) (right : GoodOn b c) : GoodOn a c := by
  intro n hn hu
  by_cases h : n < b
  · exact left n hn h
  · exact right n (by omega) hu

set_option maxRecDepth 12000 in
private theorem rows2001 : GoodOn 2001 3025 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows3025 : GoodOn 3025 4049 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows4049 : GoodOn 4049 5073 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows5073 : GoodOn 5073 6097 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows6097 : GoodOn 6097 7121 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows7121 : GoodOn 7121 8145 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows8145 : GoodOn 8145 9169 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows9169 : GoodOn 9169 10193 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows10193 : GoodOn 10193 11217 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows11217 : GoodOn 11217 12241 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows12241 : GoodOn 12241 13265 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows13265 : GoodOn 13265 14289 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows14289 : GoodOn 14289 15313 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows15313 : GoodOn 15313 16337 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows16337 : GoodOn 16337 17361 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows17361 : GoodOn 17361 18385 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows18385 : GoodOn 18385 19409 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows19409 : GoodOn 19409 20433 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows20433 : GoodOn 20433 21457 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows21457 : GoodOn 21457 22481 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows22481 : GoodOn 22481 23505 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows23505 : GoodOn 23505 24529 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows24529 : GoodOn 24529 25553 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows25553 : GoodOn 25553 26577 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows26577 : GoodOn 26577 27601 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows27601 : GoodOn 27601 28625 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows28625 : GoodOn 28625 29649 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows29649 : GoodOn 29649 30673 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows30673 : GoodOn 30673 31697 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows31697 : GoodOn 31697 32721 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows32721 : GoodOn 32721 33745 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows33745 : GoodOn 33745 34769 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows34769 : GoodOn 34769 35793 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows35793 : GoodOn 35793 36817 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows36817 : GoodOn 36817 37841 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows37841 : GoodOn 37841 38865 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows38865 : GoodOn 38865 39889 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows39889 : GoodOn 39889 40913 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows40913 : GoodOn 40913 41937 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows41937 : GoodOn 41937 42961 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows42961 : GoodOn 42961 43985 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows43985 : GoodOn 43985 45009 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows45009 : GoodOn 45009 46033 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows46033 : GoodOn 46033 47057 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows47057 : GoodOn 47057 48081 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows48081 : GoodOn 48081 49105 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows49105 : GoodOn 49105 50129 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows50129 : GoodOn 50129 51153 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows51153 : GoodOn 51153 52177 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows52177 : GoodOn 52177 53201 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows53201 : GoodOn 53201 54225 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows54225 : GoodOn 54225 55249 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows55249 : GoodOn 55249 56273 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows56273 : GoodOn 56273 57297 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows57297 : GoodOn 57297 58321 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows58321 : GoodOn 58321 59345 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows59345 : GoodOn 59345 60369 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows60369 : GoodOn 60369 61393 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows61393 : GoodOn 61393 62417 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows62417 : GoodOn 62417 63441 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows63441 : GoodOn 63441 64465 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows64465 : GoodOn 64465 65489 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows65489 : GoodOn 65489 66513 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows66513 : GoodOn 66513 67537 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows67537 : GoodOn 67537 68561 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows68561 : GoodOn 68561 69585 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows69585 : GoodOn 69585 70609 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows70609 : GoodOn 70609 71633 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows71633 : GoodOn 71633 72657 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows72657 : GoodOn 72657 73681 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows73681 : GoodOn 73681 74705 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows74705 : GoodOn 74705 75729 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows75729 : GoodOn 75729 76753 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows76753 : GoodOn 76753 77777 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows77777 : GoodOn 77777 78801 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows78801 : GoodOn 78801 79825 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows79825 : GoodOn 79825 80849 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows80849 : GoodOn 80849 81873 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows81873 : GoodOn 81873 82897 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows82897 : GoodOn 82897 83921 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows83921 : GoodOn 83921 84945 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows84945 : GoodOn 84945 85969 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows85969 : GoodOn 85969 86993 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows86993 : GoodOn 86993 88017 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows88017 : GoodOn 88017 89041 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows89041 : GoodOn 89041 90065 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows90065 : GoodOn 90065 91089 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows91089 : GoodOn 91089 92113 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows92113 : GoodOn 92113 93137 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows93137 : GoodOn 93137 94161 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows94161 : GoodOn 94161 95185 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows95185 : GoodOn 95185 96209 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows96209 : GoodOn 96209 97233 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows97233 : GoodOn 97233 98257 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows98257 : GoodOn 98257 99281 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows99281 : GoodOn 99281 100305 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows100305 : GoodOn 100305 101329 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows101329 : GoodOn 101329 102353 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows102353 : GoodOn 102353 103377 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows103377 : GoodOn 103377 104401 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows104401 : GoodOn 104401 105425 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows105425 : GoodOn 105425 106449 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows106449 : GoodOn 106449 107473 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows107473 : GoodOn 107473 108497 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows108497 : GoodOn 108497 109521 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows109521 : GoodOn 109521 110545 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows110545 : GoodOn 110545 111569 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows111569 : GoodOn 111569 112593 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows112593 : GoodOn 112593 113617 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows113617 : GoodOn 113617 114641 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows114641 : GoodOn 114641 115665 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows115665 : GoodOn 115665 116689 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows116689 : GoodOn 116689 117713 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows117713 : GoodOn 117713 118737 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows118737 : GoodOn 118737 119761 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows119761 : GoodOn 119761 120785 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows120785 : GoodOn 120785 121809 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows121809 : GoodOn 121809 122833 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows122833 : GoodOn 122833 123857 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows123857 : GoodOn 123857 124881 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows124881 : GoodOn 124881 125905 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows125905 : GoodOn 125905 126929 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows126929 : GoodOn 126929 127953 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows127953 : GoodOn 127953 128977 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows128977 : GoodOn 128977 130001 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows130001 : GoodOn 130001 131025 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows131025 : GoodOn 131025 132049 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows132049 : GoodOn 132049 133073 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows133073 : GoodOn 133073 134097 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows134097 : GoodOn 134097 135121 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows135121 : GoodOn 135121 136145 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows136145 : GoodOn 136145 137169 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows137169 : GoodOn 137169 138193 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows138193 : GoodOn 138193 139217 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows139217 : GoodOn 139217 140241 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows140241 : GoodOn 140241 141265 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows141265 : GoodOn 141265 142289 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows142289 : GoodOn 142289 143313 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows143313 : GoodOn 143313 144337 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows144337 : GoodOn 144337 145361 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows145361 : GoodOn 145361 146385 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows146385 : GoodOn 146385 147409 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows147409 : GoodOn 147409 148433 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows148433 : GoodOn 148433 149457 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows149457 : GoodOn 149457 150481 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows150481 : GoodOn 150481 151505 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows151505 : GoodOn 151505 152529 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows152529 : GoodOn 152529 153553 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows153553 : GoodOn 153553 154577 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows154577 : GoodOn 154577 155601 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows155601 : GoodOn 155601 156625 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows156625 : GoodOn 156625 157649 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows157649 : GoodOn 157649 158673 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows158673 : GoodOn 158673 159697 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows159697 : GoodOn 159697 160721 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows160721 : GoodOn 160721 161745 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows161745 : GoodOn 161745 162769 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows162769 : GoodOn 162769 163793 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows163793 : GoodOn 163793 164817 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows164817 : GoodOn 164817 165841 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows165841 : GoodOn 165841 166865 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows166865 : GoodOn 166865 167889 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows167889 : GoodOn 167889 168913 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows168913 : GoodOn 168913 169937 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows169937 : GoodOn 169937 170961 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows170961 : GoodOn 170961 171985 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows171985 : GoodOn 171985 173009 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows173009 : GoodOn 173009 174033 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows174033 : GoodOn 174033 175057 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows175057 : GoodOn 175057 176081 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows176081 : GoodOn 176081 177105 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows177105 : GoodOn 177105 178129 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows178129 : GoodOn 178129 179153 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows179153 : GoodOn 179153 180177 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows180177 : GoodOn 180177 181201 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows181201 : GoodOn 181201 182225 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows182225 : GoodOn 182225 183249 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows183249 : GoodOn 183249 184273 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows184273 : GoodOn 184273 185297 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows185297 : GoodOn 185297 186321 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows186321 : GoodOn 186321 187345 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows187345 : GoodOn 187345 188369 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows188369 : GoodOn 188369 189393 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows189393 : GoodOn 189393 190417 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows190417 : GoodOn 190417 191441 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows191441 : GoodOn 191441 192465 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows192465 : GoodOn 192465 193489 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows193489 : GoodOn 193489 194513 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows194513 : GoodOn 194513 195537 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows195537 : GoodOn 195537 196561 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows196561 : GoodOn 196561 197585 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows197585 : GoodOn 197585 198609 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows198609 : GoodOn 198609 199633 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows199633 : GoodOn 199633 200657 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows200657 : GoodOn 200657 201681 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows201681 : GoodOn 201681 202705 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows202705 : GoodOn 202705 203729 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows203729 : GoodOn 203729 204753 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows204753 : GoodOn 204753 205777 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows205777 : GoodOn 205777 206801 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows206801 : GoodOn 206801 207825 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows207825 : GoodOn 207825 208849 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows208849 : GoodOn 208849 209873 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows209873 : GoodOn 209873 210897 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows210897 : GoodOn 210897 211921 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows211921 : GoodOn 211921 212945 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows212945 : GoodOn 212945 213969 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows213969 : GoodOn 213969 214993 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows214993 : GoodOn 214993 216017 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows216017 : GoodOn 216017 217041 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows217041 : GoodOn 217041 218065 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows218065 : GoodOn 218065 219089 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows219089 : GoodOn 219089 220113 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows220113 : GoodOn 220113 221137 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows221137 : GoodOn 221137 222161 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows222161 : GoodOn 222161 223185 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows223185 : GoodOn 223185 224209 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows224209 : GoodOn 224209 225233 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows225233 : GoodOn 225233 226257 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows226257 : GoodOn 226257 227281 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows227281 : GoodOn 227281 228305 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows228305 : GoodOn 228305 229329 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows229329 : GoodOn 229329 230353 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows230353 : GoodOn 230353 231377 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows231377 : GoodOn 231377 232401 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows232401 : GoodOn 232401 233425 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows233425 : GoodOn 233425 234449 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows234449 : GoodOn 234449 235473 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows235473 : GoodOn 235473 236497 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows236497 : GoodOn 236497 237521 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows237521 : GoodOn 237521 238545 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows238545 : GoodOn 238545 239569 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows239569 : GoodOn 239569 240593 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows240593 : GoodOn 240593 241617 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows241617 : GoodOn 241617 242641 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows242641 : GoodOn 242641 243665 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows243665 : GoodOn 243665 244689 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows244689 : GoodOn 244689 245713 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows245713 : GoodOn 245713 246737 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows246737 : GoodOn 246737 247761 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows247761 : GoodOn 247761 248785 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows248785 : GoodOn 248785 249809 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows249809 : GoodOn 249809 250833 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows250833 : GoodOn 250833 251857 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows251857 : GoodOn 251857 252881 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows252881 : GoodOn 252881 253905 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows253905 : GoodOn 253905 254929 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows254929 : GoodOn 254929 255953 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows255953 : GoodOn 255953 256977 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows256977 : GoodOn 256977 258001 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows258001 : GoodOn 258001 259025 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows259025 : GoodOn 259025 260049 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows260049 : GoodOn 260049 261073 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows261073 : GoodOn 261073 262097 :=
  window (width := 1024) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem rows262097 : GoodOn 262097 262144 :=
  window (width := 47) (by decide +kernel)

theorem finite_window : GoodOn 2001 262144 :=
  (join (join (join (join (join (join (join (join rows2001 rows3025) (join rows4049 rows5073)) (join (join rows6097 rows7121) (join rows8145 rows9169))) (join (join (join rows10193 rows11217) (join rows12241 rows13265)) (join (join rows14289 rows15313) (join rows16337 rows17361)))) (join (join (join (join rows18385 rows19409) (join rows20433 rows21457)) (join (join rows22481 rows23505) (join rows24529 rows25553))) (join (join (join rows26577 rows27601) (join rows28625 rows29649)) (join (join rows30673 rows31697) (join rows32721 rows33745))))) (join (join (join (join (join rows34769 rows35793) (join rows36817 rows37841)) (join (join rows38865 rows39889) (join rows40913 rows41937))) (join (join (join rows42961 rows43985) (join rows45009 rows46033)) (join (join rows47057 rows48081) (join rows49105 rows50129)))) (join (join (join (join rows51153 rows52177) (join rows53201 rows54225)) (join (join rows55249 rows56273) (join rows57297 rows58321))) (join (join (join rows59345 rows60369) (join rows61393 rows62417)) (join (join rows63441 rows64465) (join rows65489 rows66513)))))) (join (join (join (join (join (join rows67537 rows68561) (join rows69585 rows70609)) (join (join rows71633 rows72657) (join rows73681 rows74705))) (join (join (join rows75729 rows76753) (join rows77777 rows78801)) (join (join rows79825 rows80849) (join rows81873 rows82897)))) (join (join (join (join rows83921 rows84945) (join rows85969 rows86993)) (join (join rows88017 rows89041) (join rows90065 rows91089))) (join (join (join rows92113 rows93137) (join rows94161 rows95185)) (join (join rows96209 rows97233) (join rows98257 rows99281))))) (join (join (join (join (join rows100305 rows101329) (join rows102353 rows103377)) (join (join rows104401 rows105425) (join rows106449 rows107473))) (join (join (join rows108497 rows109521) (join rows110545 rows111569)) (join (join rows112593 rows113617) (join rows114641 rows115665)))) (join (join (join (join rows116689 rows117713) (join rows118737 rows119761)) (join (join rows120785 rows121809) (join rows122833 rows123857))) (join (join (join rows124881 rows125905) (join rows126929 rows127953)) (join (join rows128977 rows130001) (join rows131025 rows132049))))))) (join (join (join (join (join (join (join rows133073 rows134097) (join rows135121 rows136145)) (join (join rows137169 rows138193) (join rows139217 rows140241))) (join (join (join rows141265 rows142289) (join rows143313 rows144337)) (join (join rows145361 rows146385) (join rows147409 rows148433)))) (join (join (join (join rows149457 rows150481) (join rows151505 rows152529)) (join (join rows153553 rows154577) (join rows155601 rows156625))) (join (join (join rows157649 rows158673) (join rows159697 rows160721)) (join (join rows161745 rows162769) (join rows163793 rows164817))))) (join (join (join (join (join rows165841 rows166865) (join rows167889 rows168913)) (join (join rows169937 rows170961) (join rows171985 rows173009))) (join (join (join rows174033 rows175057) (join rows176081 rows177105)) (join (join rows178129 rows179153) (join rows180177 rows181201)))) (join (join (join (join rows182225 rows183249) (join rows184273 rows185297)) (join (join rows186321 rows187345) (join rows188369 rows189393))) (join (join (join rows190417 rows191441) (join rows192465 rows193489)) (join (join rows194513 rows195537) (join rows196561 rows197585)))))) (join (join (join (join (join (join rows198609 rows199633) (join rows200657 rows201681)) (join (join rows202705 rows203729) (join rows204753 rows205777))) (join (join (join rows206801 rows207825) (join rows208849 rows209873)) (join (join rows210897 rows211921) (join rows212945 rows213969)))) (join (join (join (join rows214993 rows216017) (join rows217041 rows218065)) (join (join rows219089 rows220113) (join rows221137 rows222161))) (join (join (join rows223185 rows224209) (join rows225233 rows226257)) (join (join rows227281 rows228305) (join rows229329 rows230353))))) (join (join (join (join (join rows231377 rows232401) (join rows233425 rows234449)) (join (join rows235473 rows236497) (join rows237521 rows238545))) (join (join (join rows239569 rows240593) (join rows241617 rows242641)) (join (join rows243665 rows244689) (join rows245713 rows246737)))) (join (join (join (join rows247761 rows248785) (join rows249809 rows250833)) (join (join rows251857 rows252881) (join rows253905 rows254929))) (join (join (join rows255953 rows256977) (join rows258001 rows259025)) (join (join rows260049 rows261073) rows262097)))))))

end ShortPrimeWitness


namespace ShortPrimeWitness

/-- At n = 144920, a small proper divisor rules out each of the first 275 indices.
They are packed in 13-bit slots in increasing order of the index. -/
private def factorAt (k : ℕ) : ℕ := (0x8006002002800800e00200180084ae0020098008006002008800800a002001800800e00200280080060020028008076002001800800a0020038008006002006800805600200180080860020028008006002038800800a002001800800a0020148008006002002800801a00200180080560020178008006002003800800a00200180080220020028008006002002800800e002001800800a00200980080060020068008092002001800800e0020028008006002035800800a002001800800a0020038008006002002800801a002001800809e0020038008006002056800800a002001800805200200280080060020028008022002001800800a0020158008006002003800800e002001800805e0020028008006002009800800a002001800800a00202180080060020028008022002001800800e0020298008006002006800800a002001800800e00200280080060020028008026002001800800a0020038008006002008800801a002001800805e0020028008006002003800800a002001800800a0020098008006002002800800e00200180087f60020088008006002006800800a002001800808e00200280080060020028008076002001800800a002 >>> (13*(k-1))) % 8192

set_option maxRecDepth 12000 in
/-- The cutoff k ≤ 276 in the registered statement is sharp. -/
theorem sharp_index :
    Nat.Prime (276*(144920-276)-1) ∧
      ∀ k : ℕ, 1 ≤ k → k < 276 → ¬ Nat.Prime (k*(144920-k)-1) := by
  refine ⟨prime_of_check (fun _ => all_dvd_wheel) (by decide +kernel), ?_⟩
  let tested (k : ℕ) : Bool :=
    let p := k*(144920-k)-1
    let d := factorAt k
    2 ≤ d && d < p && p % d == 0
  have h : consecutive tested 1 275 = true := by decide +kernel
  intro k hk hu
  have test := consecutive_sound h (i := k-1) (by omega)
  rw [show 1+(k-1)=k by omega] at test
  simp only [tested, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at test
  exact Nat.not_prime_of_dvd_of_lt (Nat.dvd_of_mod_eq_zero test.2) test.1.1 test.1.2

end ShortPrimeWitness

theorem OMA.solution : OMA.R_OeisA109909_conjecture_R1_H2_R1.H1 := by
  intro n hlo hhi
  exact ShortPrimeWitness.finite_window n (by omega) hhi
