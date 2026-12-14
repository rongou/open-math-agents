import OMAReductions.R_OeisA247824_conjecture_1_R1_H1_R1_H3_R1

/-!
# Prime-index partners through 201000

A search matched p_m-q*m to q*n-p_n for all 199000 input indices. For
198714 of them, m≤28049362 and 9≤q≤19. For the other 286 the check tables
specify the exact partner, using the low 18 bits of each field for n and
the high bits for the correction to m. The largest partner prime is
75397249231, at index 3141505294.

For replication, enumerate prime indices to 28049362 and build dictionaries
of p_m-q*m for q=9,...,19. For the remaining n and q=20,...,24, sieve a
short interval near a root of x-q*pi(x)=q*n-p_n, with pi counted at both
endpoints. Each prime x gives its index m and an exact integer equality.
The reduction specifies the hard partners and leaves their primality and
rank to check. The quotient-sieve recurrence is proved here.
Source of the sequence: https://oeis.org/A247824
-/
namespace OMA.R_OeisA247824_conjecture_1_R1_H1_R1_H3_R1_H1_R1

/-- The endpoint and quotient recurrence for the prime-counting sieve. -/
def H1 : Prop :=
  (∀ x : ℕ, ((Finset.Icc 2 x).filter (fun t => t.Prime ∨ x.sqrt<t.minFac)).card =
    Nat.count Nat.Prime (x+1)) ∧
  (∀ p x : ℕ, p.Prime → p*p≤x →
    let S := fun a y : ℕ => ((Finset.Icc 2 y).filter (fun t => t.Prime ∨ a<t.minFac)).card
    S (p-1) x + S (p-1) (p-1) = S p x + S (p-1) (x/p))


/-- The 198714 indices with an early partner. The packed 18-bit integers name the
286 exceptional inputs in the same order as the two explicit check tables. -/
def H2 : Prop := ∀ n : ℕ, 2000<n → n≤201000 →
  (∀ i : Fin 286, Nat.land (Nat.shiftRight 0x63d3935acc2a9ecd70888770daeba59ebbf9abb82acd89d38674d79a2aa636296c5a2c6385fd606c776f5db5d25cfcd4aefba926d55eb354ec6aaab96291bca448e911ea351a81dc9a21652b99014e39758bfce2f638b1360f1c82c5e06ca81b0e06bf7a8c5df4b685c979d85abc166fe59b25433850cad32f44bf812c954a56d0fb6412b4f8113adc8e6e036f78d4c7232330d8ec2c9f0b11c2a9b0a9fc2a730a4bc26fb09b4c26230303c0bfb02dec094b00e4bd3e2f36eba632e931b84b2e0a5b78aade27b7882dde8b7706db88b653ed5f5b4c8ed0d2b3962ce0fb37d2cdf1b3766cd67b020ac06faceb2b2e0ac536b023ac07eaed8aba86aea0aba6eae96aba56ae8faadcaab6faadbaa748a875aa03aa74ca9c41a71029bd2a57de95bda52c28ad6a07a28125a046a810ea02ba7af09eb1e795c9da4e768d9d6f674db9d2ca74a59d27a749b9d26a74999d24674909d09e737b9cc7a6fde9aa2a69379a362688b98c4a59e296086576e93f3a4faf93e9a4aa4900ea3f308ed7639878d03a31358c4d231328c4c6312e8c486311b8c45630aa8b10e2c428b0e62c378b0aa285f8a16224b2892ba24ab891ee23e88889e22228885a214d884fe20748785e1d96876321a568689219048638e18e18554e0f5a83bd20e698283209aa81b4e06c4814b9ed6e79bd1dbfa75071bc746c6f1a3c962dc58a7a61f09865f5db6176d65cc296eef5b47d6ad05aa49647059195645e569514de252cd9475851d51474d51d31474b51d29474951d05431a4e15138514e1413617483491e9a440c10bbb416250130404bcf8063dff8ee553b944e3a8382a4df4f36f00dba336410d90036378d78d35de8d64134ea4d39d30b3c9b44240e87ba11cd2c5f541022c37200c90028a9 (18*i.val)) 262143 ≠ n) →
  ∃ m q : ℕ, 0 < m ∧ m≤28049362 ∧ 9≤q ∧ q≤19 ∧
    let s := Nat.nth Nat.Prime (n-1)
    let p := q*(m+n)-s
    s≤q*(m+n) ∧ p.Prime ∧ ((Finset.Icc 2 (p-1)).filter (fun v => v.Prime ∨ (p-1).sqrt<v.minFac)).card=m-1

/-- Check the specified primes and ranks for exceptional partners 1 through 143. -/
def H3 : Prop := ∀ j : Fin 143,
  let row := Nat.land (Nat.shiftRight 0x67be74a5682a749e68c2749b68f2749a674a74996646749166567490631a74275e86737b620a731e65166fde4eba6a8a4bbe69374dce68d84f26688b4cce63124bfa59e244325821453e576e2dfa4fce28924faf28be4fa63a124aa440e6403a3d563f30268e3b5d19f6398732a2340e1dfa3135295a31341e5231321f0631311dbe312e1dfa31211e52311b1dd6311511ee30aa20da2c4321062c4220fa2c39211a2c37215e2c2a1a7a285f1b1e2858097224b2077624ae067224ab0172247b02ba23e80bde22270c5622220d4a22160cf6214d0e8a213f0bd6207406021e1700021d96008e1d8c14a21a5615761a241e4e1904149218e313fa18e120f615531b5e0f5a22c60ef423760e6933fa0a0c35fa09aa409a06d3414206c4339a052e2acded6e3725e6f44abddbfa3741d41c5d61bc7449bdb1bc59a1a3c953dd8b714ae18a7a30c587c228d9865f2e8176d82e8576d64d01730a49bd6eef4f696d1f461d6ad043e16a9259896470590164655941645e23fd5a540c114de206614b36049547580819475405a1474d05bd474c05cd474b065d474a05bd474903414741126d431a2325385423e5385119bd385032a136173a4120d246ed1e9a45f5103059c10bbb5ae905894e0901304e95012f4a8cf8064cb4f7fe4030ee553f7cee514778e3a84850e0a94388df4f4e10dbc04e54dba34cf8d9044cf8d9004c38d8de36c4d78d3234d77a3464d6414a40d3a949ecd39d4eecc2cf6ba49b447798903a4f6c7ba14e70734b4c245f54287c408b3cb83720561432404a5028a9 (32*j.val)) 4294967295
  let n := Nat.land row 262143
  let s := Nat.nth Nat.Prime (n-1)
  let coeff : ℕ × ℕ × ℕ := (20,955,69707472)
  let q := coeff.1
  let m := coeff.2.2+coeff.2.1*(q*n-s)/1024+row/262144
  let p := q*(m+n)-s
  0 < m ∧ s≤q*(m+n) ∧ p.Prime ∧ ((Finset.Icc 2 (p-1)).filter (fun v => v.Prime ∨ (p-1).sqrt<v.minFac)).card=m-1

/-- Check the specified primes and ranks for exceptional partners 144 through 286. -/
def H4 : Prop := ∀ j : Fin 143,
  let row := Nat.land (Nat.shiftRight 0x18f4e002135ac00030aa7269acd700b9a221dcbc30dae73c2e967a376bbf9a8ceaee0ae8eacd85dc674e1572e74d7874e68aa7b52636279025b162e262c63000217f50eda06c73d8ddbd7b5b1b5d2bae973f3d6c54aef362aea494deed55e612acd5353b2c6aa685eae584b8691bc369e912332d6911e29568d462d4681dc634268856c1a52b9555a40532f823975409a2ff32e522f634d922c4d1dc20f1c190e0b17124a06ca138606c310b606bf15f1ea3107cddf4b63fda17248dd79d82f556af03af966fe393166c92a2543382ea5432b000132f400d92fe00d3d2c950969295b459d0fb6377d04ad3f38f8114ec4eb725e9ce6e04b68dbde7310d4c77c888c8c60770d8e5ac70b276ceb0b11600f0aa6607b0a9f5d6b0a9c60730a4b56ef09be562309b457cb09885267030352b702fe523702de57e302524f9300e44c42f4f8527af36e2eeee98c2aeee9312386e12c233ae0a51c6ede2a1d52de271d22de201d52dde81a22ddc110dadb88167ad94f158ed5f521d6d3232456d0d2193ece5818eece0f1882cdf4193ecdf11856cdd91a56cd67332ac082301ac06f3da2b3ac3fdab2e045feb14d33aeb02333e6b01f3372aed8364eaea1337eaea0359aae9b36beae9636e6ae95344aae8f2e8eab722f02ab6f2ffeab6e36daa7482f02a1d632a2a03a49a29d32488e9c414a729c404b3e9bd25e7295f7591695bd5e5a94b057768ad6603281e85ed681255fae811a6022810e60ce80ae70d27af072aa7ac761f6795c662a769366d2768d5ee275bd6a3674db66ce74b2 (32*j.val)) 4294967295
  let n := Nat.land row 262143
  let s := Nat.nth Nat.Prime (n-1)
  let coeff : ℕ × ℕ × ℕ := if j.val<78 then (20,955,69707472) else if j.val<121 then (21,973,179982752) else if j.val<138 then (22,980,465743206) else if j.val<141 then (23,957,1208211420) else (24,997,3140412708)
  let q := coeff.1
  let m := coeff.2.2+coeff.2.1*(q*n-s)/1024+row/262144
  let p := q*(m+n)-s
  0 < m ∧ s≤q*(m+n) ∧ p.Prime ∧ ((Finset.Icc 2 (p-1)).filter (fun v => v.Prime ∨ (p-1).sqrt<v.minFac)).card=m-1

/-- Removing composites with least factor p counts exactly the surviving cofactors. -/
theorem next_sieve {p x : ℕ} (hp : p.Prime) :
    let S := fun a : ℕ => (Finset.Icc 2 x).filter (fun t => t.Prime ∨ a<t.minFac)
    (S (p-1)).card = (S p).card +
      ((Finset.Icc p (x/p)).filter (fun k => p≤k.minFac)).card := by
  let A := (Finset.Icc 2 x).filter (fun t => t.Prime ∨ p-1<t.minFac)
  let B := (Finset.Icc 2 x).filter (fun t => t.Prime ∨ p<t.minFac)
  let C := (Finset.Icc p (x/p)).filter (fun k => p≤k.minFac)
  have hp2 := hp.two_le
  have sub : B ⊆ A := by
    intro t ht
    obtain ⟨hx,pr|lt⟩ := Finset.mem_filter.mp ht
    · exact Finset.mem_filter.mpr ⟨hx,Or.inl pr⟩
    · exact Finset.mem_filter.mpr ⟨hx,Or.inr (by omega)⟩
  have law {k : ℕ} (hk : p≤k) (hr : p≤k.minFac) : (p*k).minFac=p := by
    apply le_antisymm (Nat.minFac_le_of_dvd hp2 (dvd_mul_right _ _))
    have pos : 1<p*k := by nlinarith
    have prime := Nat.minFac_prime (by omega : p*k≠1)
    rcases prime.dvd_mul.mp (Nat.minFac_dvd (p*k)) with left|right
    · exact le_of_eq ((Nat.prime_dvd_prime_iff_eq prime hp).mp left).symm
    · exact hr.trans (Nat.minFac_le_of_dvd prime.two_le right)
  have card : C.card=(A\B).card := by
    apply Finset.card_bij (fun k _ => p*k)
    · intro k hk
      obtain ⟨range,rough⟩ := Finset.mem_filter.mp hk
      obtain ⟨kl,kh⟩ := Finset.mem_Icc.mp range
      have lo : 2≤p*k := by nlinarith
      have hi : p*k≤x := by simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le hp.pos).mp kh
      have pick := law kl rough
      have composite : ¬ (p*k).Prime := by
        intro h
        have div := (Nat.dvd_prime h).mp (dvd_mul_right p k)
        rcases div with same|same <;> nlinarith
      apply Finset.mem_sdiff.mpr
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨lo,hi⟩,Or.inr (by omega)⟩,?_⟩
      intro h
      rcases (Finset.mem_filter.mp h).2 with pr|lt
      · exact composite pr
      · omega
    · intro i _ j _ eq
      exact Nat.eq_of_mul_eq_mul_left hp.pos eq
    · intro t ht
      obtain ⟨ha,hb⟩ := Finset.mem_sdiff.mp ht
      obtain ⟨range,prior⟩ := Finset.mem_filter.mp ha
      have miss : ¬ (t.Prime ∨ p<t.minFac) := fun h => hb (Finset.mem_filter.mpr ⟨range,h⟩)
      have composite : ¬t.Prime := fun pr => miss (Or.inl pr)
      have least : t.minFac=p := by rcases prior with h|h; exact (composite h).elim; omega
      obtain ⟨k,eq⟩ := (least ▸ Nat.minFac_dvd t : p∣t)
      have bounds := Finset.mem_Icc.mp range
      have kn : 1<k := by
        by_contra h
        have : k=0 ∨ k=1 := by omega
        rcases this with h|h <;> subst k <;> simp_all
      have kpr := Nat.minFac_prime (by omega : k≠1)
      have kd : k.minFac∣t := (Nat.minFac_dvd k).trans (eq ▸ dvd_mul_left k p)
      have rough : p≤k.minFac := least ▸ Nat.minFac_le_of_dvd kpr.two_le kd
      have kl : p≤k := rough.trans (Nat.minFac_le (by omega))
      have kh : k≤x/p := (Nat.le_div_iff_mul_le hp.pos).mpr (by simpa [eq,Nat.mul_comm] using bounds.2)
      exact ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨kl,kh⟩,rough⟩,eq.symm⟩
  change A.card=B.card+C.card
  have total := Finset.card_sdiff_add_card_eq_card sub
  omega

theorem sieve_rank (x : ℕ) :
    ((Finset.Icc 2 x).filter (fun t => t.Prime ∨ x.sqrt<t.minFac)).card = Nat.count Nat.Prime (x+1) := by
  rw [Nat.count_eq_card_filter_range]
  congr 1
  ext t
  simp only [Finset.mem_filter,Finset.mem_Icc,Finset.mem_range]
  constructor
  · rintro ⟨⟨h2,hx⟩,pr|lt⟩
    · exact ⟨by omega,pr⟩
    · refine ⟨by omega,?_⟩
      by_contra np
      have le := Nat.le_sqrt'.mpr ((Nat.minFac_sq_le_self (by omega : 0<t) np).trans hx)
      omega
  · rintro ⟨hx,pr⟩
    exact ⟨⟨pr.two_le,by omega⟩,Or.inl pr⟩


theorem quotient_sieve {p x : ℕ} (hp : p.Prime) (bound : p*p≤x) :
    let S := fun a y : ℕ => ((Finset.Icc 2 y).filter (fun t => t.Prime ∨ a<t.minFac)).card
    S (p-1) x + S (p-1) (p-1) = S p x + S (p-1) (x/p) := by
  let F := (Finset.Icc 2 (x/p)).filter (fun k => k.Prime ∨ p-1<k.minFac)
  let D := (Finset.Icc 2 (p-1)).filter (fun k => k.Prime ∨ p-1<k.minFac)
  let C := (Finset.Icc p (x/p)).filter (fun k => p≤k.minFac)
  have hp2 := hp.two_le
  have room := (Nat.le_div_iff_mul_le hp.pos).mpr bound
  have sub : D ⊆ F := by
    intro k hk
    obtain ⟨range,good⟩ := Finset.mem_filter.mp hk
    obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp range
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨lo,by omega⟩,good⟩
  have diff : F\D=C := by
    ext k
    simp only [F,D,C,Finset.mem_sdiff,Finset.mem_filter,Finset.mem_Icc]
    constructor
    · rintro ⟨⟨⟨lo,hi⟩,good⟩,miss⟩
      have kl : p≤k := by by_contra h; exact miss ⟨⟨lo,by omega⟩,good⟩
      refine ⟨⟨kl,hi⟩,?_⟩
      rcases good with pr|rough
      · simpa [pr.minFac_eq] using kl
      · omega
    · rintro ⟨⟨kl,kh⟩,rough⟩
      exact ⟨⟨⟨by omega,kh⟩,Or.inr (by omega)⟩,fun h => (by omega : ¬k≤p-1) h.1.2⟩
  have count := Finset.card_sdiff_add_card_eq_card sub
  rw [diff] at count
  have remove := next_sieve (x:=x) hp
  change ((Finset.Icc 2 x).filter (fun t => t.Prime ∨ p-1<t.minFac)).card =
    ((Finset.Icc 2 x).filter (fun t => t.Prime ∨ p<t.minFac)).card + C.card at remove
  change ((Finset.Icc 2 x).filter (fun t => t.Prime ∨ p-1<t.minFac)).card + D.card =
    ((Finset.Icc 2 x).filter (fun t => t.Prime ∨ p<t.minFac)).card + F.card
  omega


theorem checked_sieve : H1 :=
  ⟨sieve_rank,fun _ _ pr bound => quotient_sieve pr bound⟩

private theorem witness_of_rank {n m q : ℕ}
    (sieve : ∀ x : ℕ, ((Finset.Icc 2 x).filter (fun t => t.Prime ∨ x.sqrt<t.minFac)).card =
      Nat.count Nat.Prime (x+1)) (hm : 0 < m) (lo : Nat.nth Nat.Prime (n-1)≤q*(m+n))
    (prime : (q*(m+n)-Nat.nth Nat.Prime (n-1)).Prime)
    (rank : let t := q*(m+n)-Nat.nth Nat.Prime (n-1)
      ((Finset.Icc 2 (t-1)).filter (fun v => v.Prime ∨ (t-1).sqrt<v.minFac)).card=m-1) :
    ({ m : ℕ | 0 < m ∧ (m + n) ∣ (Nat.nth Nat.Prime (m - 1) + Nat.nth Nat.Prime (n - 1)) }).Nonempty := by
  let t := q*(m+n)-Nat.nth Nat.Prime (n-1)
  have lower : 2≤t := prime.two_le
  have step : t-1+1=t := by omega
  have count : Nat.count Nat.Prime t=m-1 := by
    rw [← step,← sieve]
    exact rank
  have nth : Nat.nth Nat.Prime (m-1)=t := by rw [← count]; exact Nat.nth_count prime
  refine ⟨m,hm,?_⟩
  rw [nth]
  change (m+n) ∣ q*(m+n)-Nat.nth Nat.Prime (n-1)+Nat.nth Nat.Prime (n-1)
  rw [Nat.sub_add_cancel lo]
  exact dvd_mul_left _ _

set_option maxHeartbeats 0 in
private theorem align0 : ∀ j : Fin 143, Nat.land (Nat.shiftRight 0x63d3935acc2a9ecd70888770daeba59ebbf9abb82acd89d38674d79a2aa636296c5a2c6385fd606c776f5db5d25cfcd4aefba926d55eb354ec6aaab96291bca448e911ea351a81dc9a21652b99014e39758bfce2f638b1360f1c82c5e06ca81b0e06bf7a8c5df4b685c979d85abc166fe59b25433850cad32f44bf812c954a56d0fb6412b4f8113adc8e6e036f78d4c7232330d8ec2c9f0b11c2a9b0a9fc2a730a4bc26fb09b4c26230303c0bfb02dec094b00e4bd3e2f36eba632e931b84b2e0a5b78aade27b7882dde8b7706db88b653ed5f5b4c8ed0d2b3962ce0fb37d2cdf1b3766cd67b020ac06faceb2b2e0ac536b023ac07eaed8aba86aea0aba6eae96aba56ae8faadcaab6faadbaa748a875aa03aa74ca9c41a71029bd2a57de95bda52c28ad6a07a28125a046a810ea02ba7af09eb1e795c9da4e768d9d6f674db9d2ca74a59d27a749b9d26a74999d24674909d09e737b9cc7a6fde9aa2a69379a362688b98c4a59e296086576e93f3a4faf93e9a4aa4900ea3f308ed7639878d03a31358c4d231328c4c6312e8c486311b8c45630aa8b10e2c428b0e62c378b0aa285f8a16224b2892ba24ab891ee23e88889e22228885a214d884fe20748785e1d96876321a568689219048638e18e18554e0f5a83bd20e698283209aa81b4e06c4814b9ed6e79bd1dbfa75071bc746c6f1a3c962dc58a7a61f09865f5db6176d65cc296eef5b47d6ad05aa49647059195645e569514de252cd9475851d51474d51d31474b51d29474951d05431a4e15138514e1413617483491e9a440c10bbb416250130404bcf8063dff8ee553b944e3a8382a4df4f36f00dba336410d90036378d78d35de8d64134ea4d39d30b3c9b44240e87ba11cd2c5f541022c37200c90028a9 (18*j.val)) 262143 = Nat.land (Nat.land (Nat.shiftRight 0x67be74a5682a749e68c2749b68f2749a674a74996646749166567490631a74275e86737b620a731e65166fde4eba6a8a4bbe69374dce68d84f26688b4cce63124bfa59e244325821453e576e2dfa4fce28924faf28be4fa63a124aa440e6403a3d563f30268e3b5d19f6398732a2340e1dfa3135295a31341e5231321f0631311dbe312e1dfa31211e52311b1dd6311511ee30aa20da2c4321062c4220fa2c39211a2c37215e2c2a1a7a285f1b1e2858097224b2077624ae067224ab0172247b02ba23e80bde22270c5622220d4a22160cf6214d0e8a213f0bd6207406021e1700021d96008e1d8c14a21a5615761a241e4e1904149218e313fa18e120f615531b5e0f5a22c60ef423760e6933fa0a0c35fa09aa409a06d3414206c4339a052e2acded6e3725e6f44abddbfa3741d41c5d61bc7449bdb1bc59a1a3c953dd8b714ae18a7a30c587c228d9865f2e8176d82e8576d64d01730a49bd6eef4f696d1f461d6ad043e16a9259896470590164655941645e23fd5a540c114de206614b36049547580819475405a1474d05bd474c05cd474b065d474a05bd474903414741126d431a2325385423e5385119bd385032a136173a4120d246ed1e9a45f5103059c10bbb5ae905894e0901304e95012f4a8cf8064cb4f7fe4030ee553f7cee514778e3a84850e0a94388df4f4e10dbc04e54dba34cf8d9044cf8d9004c38d8de36c4d78d3234d77a3464d6414a40d3a949ecd39d4eecc2cf6ba49b447798903a4f6c7ba14e70734b4c245f54287c408b3cb83720561432404a5028a9 (32*j.val)) 4294967295) 262143 := by decide +kernel

private theorem exceptional0 (sieve : H1) (check : H3) (j : Fin 143) :
    let n := Nat.land (Nat.shiftRight 0x63d3935acc2a9ecd70888770daeba59ebbf9abb82acd89d38674d79a2aa636296c5a2c6385fd606c776f5db5d25cfcd4aefba926d55eb354ec6aaab96291bca448e911ea351a81dc9a21652b99014e39758bfce2f638b1360f1c82c5e06ca81b0e06bf7a8c5df4b685c979d85abc166fe59b25433850cad32f44bf812c954a56d0fb6412b4f8113adc8e6e036f78d4c7232330d8ec2c9f0b11c2a9b0a9fc2a730a4bc26fb09b4c26230303c0bfb02dec094b00e4bd3e2f36eba632e931b84b2e0a5b78aade27b7882dde8b7706db88b653ed5f5b4c8ed0d2b3962ce0fb37d2cdf1b3766cd67b020ac06faceb2b2e0ac536b023ac07eaed8aba86aea0aba6eae96aba56ae8faadcaab6faadbaa748a875aa03aa74ca9c41a71029bd2a57de95bda52c28ad6a07a28125a046a810ea02ba7af09eb1e795c9da4e768d9d6f674db9d2ca74a59d27a749b9d26a74999d24674909d09e737b9cc7a6fde9aa2a69379a362688b98c4a59e296086576e93f3a4faf93e9a4aa4900ea3f308ed7639878d03a31358c4d231328c4c6312e8c486311b8c45630aa8b10e2c428b0e62c378b0aa285f8a16224b2892ba24ab891ee23e88889e22228885a214d884fe20748785e1d96876321a568689219048638e18e18554e0f5a83bd20e698283209aa81b4e06c4814b9ed6e79bd1dbfa75071bc746c6f1a3c962dc58a7a61f09865f5db6176d65cc296eef5b47d6ad05aa49647059195645e569514de252cd9475851d51474d51d31474b51d29474951d05431a4e15138514e1413617483491e9a440c10bbb416250130404bcf8063dff8ee553b944e3a8382a4df4f36f00dba336410d90036378d78d35de8d64134ea4d39d30b3c9b44240e87ba11cd2c5f541022c37200c90028a9 (18*j.val)) 262143
    ({m : ℕ | 0 < m ∧ (m+n) ∣ (Nat.nth Nat.Prime (m-1)+Nat.nth Nat.Prime (n-1))}).Nonempty := by
  have v := check j
  have h := witness_of_rank (n:=Nat.land (Nat.land (Nat.shiftRight 0x67be74a5682a749e68c2749b68f2749a674a74996646749166567490631a74275e86737b620a731e65166fde4eba6a8a4bbe69374dce68d84f26688b4cce63124bfa59e244325821453e576e2dfa4fce28924faf28be4fa63a124aa440e6403a3d563f30268e3b5d19f6398732a2340e1dfa3135295a31341e5231321f0631311dbe312e1dfa31211e52311b1dd6311511ee30aa20da2c4321062c4220fa2c39211a2c37215e2c2a1a7a285f1b1e2858097224b2077624ae067224ab0172247b02ba23e80bde22270c5622220d4a22160cf6214d0e8a213f0bd6207406021e1700021d96008e1d8c14a21a5615761a241e4e1904149218e313fa18e120f615531b5e0f5a22c60ef423760e6933fa0a0c35fa09aa409a06d3414206c4339a052e2acded6e3725e6f44abddbfa3741d41c5d61bc7449bdb1bc59a1a3c953dd8b714ae18a7a30c587c228d9865f2e8176d82e8576d64d01730a49bd6eef4f696d1f461d6ad043e16a9259896470590164655941645e23fd5a540c114de206614b36049547580819475405a1474d05bd474c05cd474b065d474a05bd474903414741126d431a2325385423e5385119bd385032a136173a4120d246ed1e9a45f5103059c10bbb5ae905894e0901304e95012f4a8cf8064cb4f7fe4030ee553f7cee514778e3a84850e0a94388df4f4e10dbc04e54dba34cf8d9044cf8d9004c38d8de36c4d78d3234d77a3464d6414a40d3a949ecd39d4eecc2cf6ba49b447798903a4f6c7ba14e70734b4c245f54287c408b3cb83720561432404a5028a9 (32*j.val)) 4294967295) 262143) sieve.1 v.1 v.2.1 v.2.2.1 v.2.2.2
  simpa only [align0 j] using h

set_option maxHeartbeats 0 in
private theorem align1 : ∀ j : Fin 143, Nat.land (Nat.shiftRight 0x63d3935acc2a9ecd70888770daeba59ebbf9abb82acd89d38674d79a2aa636296c5a2c6385fd606c776f5db5d25cfcd4aefba926d55eb354ec6aaab96291bca448e911ea351a81dc9a21652b99014e39758bfce2f638b1360f1c82c5e06ca81b0e06bf7a8c5df4b685c979d85abc166fe59b25433850cad32f44bf812c954a56d0fb6412b4f8113adc8e6e036f78d4c7232330d8ec2c9f0b11c2a9b0a9fc2a730a4bc26fb09b4c26230303c0bfb02dec094b00e4bd3e2f36eba632e931b84b2e0a5b78aade27b7882dde8b7706db88b653ed5f5b4c8ed0d2b3962ce0fb37d2cdf1b3766cd67b020ac06faceb2b2e0ac536b023ac07eaed8aba86aea0aba6eae96aba56ae8faadcaab6faadbaa748a875aa03aa74ca9c41a71029bd2a57de95bda52c28ad6a07a28125a046a810ea02ba7af09eb1e795c9da4e768d9d6f674db9d2ca74a59d27a749b9d26a74999d24674909d09e737b9cc7a6fde9aa2a69379a362688b98c4a59e296086576e93f3a4faf93e9a4aa4900ea3f308ed7639878d03a31358c4d231328c4c6312e8c486311b8c45630aa8b10e2c428b0e62c378b0aa285f8a16224b2892ba24ab891ee23e88889e22228885a214d884fe20748785e1d96876321a568689219048638e18e18554e0f5a83bd20e698283209aa81b4e06c4814b9ed6e79bd1dbfa75071bc746c6f1a3c962dc58a7a61f09865f5db6176d65cc296eef5b47d6ad05aa49647059195645e569514de252cd9475851d51474d51d31474b51d29474951d05431a4e15138514e1413617483491e9a440c10bbb416250130404bcf8063dff8ee553b944e3a8382a4df4f36f00dba336410d90036378d78d35de8d64134ea4d39d30b3c9b44240e87ba11cd2c5f541022c37200c90028a9 (18*(143+j.val))) 262143 = Nat.land (Nat.land (Nat.shiftRight 0x18f4e002135ac00030aa7269acd700b9a221dcbc30dae73c2e967a376bbf9a8ceaee0ae8eacd85dc674e1572e74d7874e68aa7b52636279025b162e262c63000217f50eda06c73d8ddbd7b5b1b5d2bae973f3d6c54aef362aea494deed55e612acd5353b2c6aa685eae584b8691bc369e912332d6911e29568d462d4681dc634268856c1a52b9555a40532f823975409a2ff32e522f634d922c4d1dc20f1c190e0b17124a06ca138606c310b606bf15f1ea3107cddf4b63fda17248dd79d82f556af03af966fe393166c92a2543382ea5432b000132f400d92fe00d3d2c950969295b459d0fb6377d04ad3f38f8114ec4eb725e9ce6e04b68dbde7310d4c77c888c8c60770d8e5ac70b276ceb0b11600f0aa6607b0a9f5d6b0a9c60730a4b56ef09be562309b457cb09885267030352b702fe523702de57e302524f9300e44c42f4f8527af36e2eeee98c2aeee9312386e12c233ae0a51c6ede2a1d52de271d22de201d52dde81a22ddc110dadb88167ad94f158ed5f521d6d3232456d0d2193ece5818eece0f1882cdf4193ecdf11856cdd91a56cd67332ac082301ac06f3da2b3ac3fdab2e045feb14d33aeb02333e6b01f3372aed8364eaea1337eaea0359aae9b36beae9636e6ae95344aae8f2e8eab722f02ab6f2ffeab6e36daa7482f02a1d632a2a03a49a29d32488e9c414a729c404b3e9bd25e7295f7591695bd5e5a94b057768ad6603281e85ed681255fae811a6022810e60ce80ae70d27af072aa7ac761f6795c662a769366d2768d5ee275bd6a3674db66ce74b2 (32*j.val)) 4294967295) 262143 := by decide +kernel

private theorem exceptional1 (sieve : H1) (check : H4) (j : Fin 143) :
    let n := Nat.land (Nat.shiftRight 0x63d3935acc2a9ecd70888770daeba59ebbf9abb82acd89d38674d79a2aa636296c5a2c6385fd606c776f5db5d25cfcd4aefba926d55eb354ec6aaab96291bca448e911ea351a81dc9a21652b99014e39758bfce2f638b1360f1c82c5e06ca81b0e06bf7a8c5df4b685c979d85abc166fe59b25433850cad32f44bf812c954a56d0fb6412b4f8113adc8e6e036f78d4c7232330d8ec2c9f0b11c2a9b0a9fc2a730a4bc26fb09b4c26230303c0bfb02dec094b00e4bd3e2f36eba632e931b84b2e0a5b78aade27b7882dde8b7706db88b653ed5f5b4c8ed0d2b3962ce0fb37d2cdf1b3766cd67b020ac06faceb2b2e0ac536b023ac07eaed8aba86aea0aba6eae96aba56ae8faadcaab6faadbaa748a875aa03aa74ca9c41a71029bd2a57de95bda52c28ad6a07a28125a046a810ea02ba7af09eb1e795c9da4e768d9d6f674db9d2ca74a59d27a749b9d26a74999d24674909d09e737b9cc7a6fde9aa2a69379a362688b98c4a59e296086576e93f3a4faf93e9a4aa4900ea3f308ed7639878d03a31358c4d231328c4c6312e8c486311b8c45630aa8b10e2c428b0e62c378b0aa285f8a16224b2892ba24ab891ee23e88889e22228885a214d884fe20748785e1d96876321a568689219048638e18e18554e0f5a83bd20e698283209aa81b4e06c4814b9ed6e79bd1dbfa75071bc746c6f1a3c962dc58a7a61f09865f5db6176d65cc296eef5b47d6ad05aa49647059195645e569514de252cd9475851d51474d51d31474b51d29474951d05431a4e15138514e1413617483491e9a440c10bbb416250130404bcf8063dff8ee553b944e3a8382a4df4f36f00dba336410d90036378d78d35de8d64134ea4d39d30b3c9b44240e87ba11cd2c5f541022c37200c90028a9 (18*(143+j.val))) 262143
    ({m : ℕ | 0 < m ∧ (m+n) ∣ (Nat.nth Nat.Prime (m-1)+Nat.nth Nat.Prime (n-1))}).Nonempty := by
  have v := check j
  have h := witness_of_rank (n:=Nat.land (Nat.land (Nat.shiftRight 0x18f4e002135ac00030aa7269acd700b9a221dcbc30dae73c2e967a376bbf9a8ceaee0ae8eacd85dc674e1572e74d7874e68aa7b52636279025b162e262c63000217f50eda06c73d8ddbd7b5b1b5d2bae973f3d6c54aef362aea494deed55e612acd5353b2c6aa685eae584b8691bc369e912332d6911e29568d462d4681dc634268856c1a52b9555a40532f823975409a2ff32e522f634d922c4d1dc20f1c190e0b17124a06ca138606c310b606bf15f1ea3107cddf4b63fda17248dd79d82f556af03af966fe393166c92a2543382ea5432b000132f400d92fe00d3d2c950969295b459d0fb6377d04ad3f38f8114ec4eb725e9ce6e04b68dbde7310d4c77c888c8c60770d8e5ac70b276ceb0b11600f0aa6607b0a9f5d6b0a9c60730a4b56ef09be562309b457cb09885267030352b702fe523702de57e302524f9300e44c42f4f8527af36e2eeee98c2aeee9312386e12c233ae0a51c6ede2a1d52de271d22de201d52dde81a22ddc110dadb88167ad94f158ed5f521d6d3232456d0d2193ece5818eece0f1882cdf4193ecdf11856cdd91a56cd67332ac082301ac06f3da2b3ac3fdab2e045feb14d33aeb02333e6b01f3372aed8364eaea1337eaea0359aae9b36beae9636e6ae95344aae8f2e8eab722f02ab6f2ffeab6e36daa7482f02a1d632a2a03a49a29d32488e9c414a729c404b3e9bd25e7295f7591695bd5e5a94b057768ad6603281e85ed681255fae811a6022810e60ce80ae70d27af072aa7ac761f6795c662a769366d2768d5ee275bd6a3674db66ce74b2 (32*j.val)) 4294967295) 262143) sieve.1 v.1 v.2.1 v.2.2.1 v.2.2.2
  simpa only [align1 j] using h

theorem main : H1 → H2 → H3 → H4 → OMA.R_OeisA247824_conjecture_1_R1_H1_R1_H3_R1.H1 := by
  intro sieve early first second n lower upper
  by_cases absent : ∀ i : Fin 286, Nat.land (Nat.shiftRight 0x63d3935acc2a9ecd70888770daeba59ebbf9abb82acd89d38674d79a2aa636296c5a2c6385fd606c776f5db5d25cfcd4aefba926d55eb354ec6aaab96291bca448e911ea351a81dc9a21652b99014e39758bfce2f638b1360f1c82c5e06ca81b0e06bf7a8c5df4b685c979d85abc166fe59b25433850cad32f44bf812c954a56d0fb6412b4f8113adc8e6e036f78d4c7232330d8ec2c9f0b11c2a9b0a9fc2a730a4bc26fb09b4c26230303c0bfb02dec094b00e4bd3e2f36eba632e931b84b2e0a5b78aade27b7882dde8b7706db88b653ed5f5b4c8ed0d2b3962ce0fb37d2cdf1b3766cd67b020ac06faceb2b2e0ac536b023ac07eaed8aba86aea0aba6eae96aba56ae8faadcaab6faadbaa748a875aa03aa74ca9c41a71029bd2a57de95bda52c28ad6a07a28125a046a810ea02ba7af09eb1e795c9da4e768d9d6f674db9d2ca74a59d27a749b9d26a74999d24674909d09e737b9cc7a6fde9aa2a69379a362688b98c4a59e296086576e93f3a4faf93e9a4aa4900ea3f308ed7639878d03a31358c4d231328c4c6312e8c486311b8c45630aa8b10e2c428b0e62c378b0aa285f8a16224b2892ba24ab891ee23e88889e22228885a214d884fe20748785e1d96876321a568689219048638e18e18554e0f5a83bd20e698283209aa81b4e06c4814b9ed6e79bd1dbfa75071bc746c6f1a3c962dc58a7a61f09865f5db6176d65cc296eef5b47d6ad05aa49647059195645e569514de252cd9475851d51474d51d31474b51d29474951d05431a4e15138514e1413617483491e9a440c10bbb416250130404bcf8063dff8ee553b944e3a8382a4df4f36f00dba336410d90036378d78d35de8d64134ea4d39d30b3c9b44240e87ba11cd2c5f541022c37200c90028a9 (18*i.val)) 262143 ≠ n
  · obtain ⟨m,q,pos,_,_,_,lo,pr,rank⟩ := early n lower upper absent
    exact witness_of_rank (n:=n) (m:=m) (q:=q) sieve.1 pos lo pr rank
  · push_neg at absent
    obtain ⟨i,hit⟩ := absent
    by_cases low : i.val<143
    · let j : Fin 143 := ⟨i.val,low⟩
      have h := exceptional0 sieve first j
      dsimp only [j] at h
      simpa only [hit] using h
    · let j : Fin 143 := ⟨i.val-143,by omega⟩
      have recover : 143+j.val=i.val := by dsimp [j]; omega
      have h := exceptional1 sieve second j
      simpa only [recover,hit] using h

end OMA.R_OeisA247824_conjecture_1_R1_H1_R1_H3_R1_H1_R1
