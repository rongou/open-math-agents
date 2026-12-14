import OMAReductions.R_wpc_one_way_functions_R1_H2_R1

namespace RSA2048Proof

private def challengeModulus : ℕ :=
  25195908475657893494027183240048398571429282126204032027777137836043662020707595556264018525880784406918290641249515082189298559149176184502808489120072844992687392807287776735971418347270261896375014971824691165077613379859095700097330459748808428401797429100642458691817195118746121515172654632282216869987549182422433637259085141865462043576798423387184774447920739934236584823824281198163815010674810451660377306056201619676256133844143603833904414952634432190114657544454178424020924616515723350778707749817125772467962926386356373289912154831438167899885040445364023527381951378636564391212010397122822120720357

-- The residue of 2 raised to the modulus, certified below in ZMod.
private def powerResidue : ℕ :=
  22601631337149623176880273132822524824224008731473133531200305106399028356619220541773085135314820601354319573998337609211038305088636747377539999229423855484451772387266719470674185803217687994507269847185394548341783155323077209942512318341182213237703661831843559659098197804997098251331705119402277732007550819335968947880285537859243720214615812687278812397959915257306523085707403134018961064598788222510653255188791483282271982766628361005371548426190769488553525636544016350447412221266536072775379015745295427441700780556572215795165707723397724634620842071922053299802622609993775415025363192903157990817695

set_option maxHeartbeats 2000000 in
private theorem power_certificate :
    (2 : ZMod challengeModulus) ^ challengeModulus = (powerResidue : ZMod challengeModulus) := by
  unfold powerResidue challengeModulus
  reduce_mod_char

private theorem gcd_certificate : (powerResidue - 2).Coprime challengeModulus := by
  unfold powerResidue challengeModulus
  decide +kernel

private def decode (l : List Bool) : ℕ :=
  l.foldl (fun acc b => 2 * acc + if b then 1 else 0) 0

private theorem decode_digits (l : List ℕ) (hl : ∀ d ∈ l, d < 2) :
    decode (l.reverse.map (fun d => d == 1)) = Nat.ofDigits 2 l := by
  induction l with
  | nil => rfl
  | cons d l ih =>
    have hd : d < 2 := hl d (by simp)
    have ht := ih (fun i hi => hl i (by simp [hi]))
    have hb : (if d == 1 then 1 else 0 : ℕ) = d := by
      have : d = 0 ∨ d = 1 := by omega
      rcases this with rfl | rfl <;> rfl
    rw [List.reverse_cons, List.map_append, decode, List.foldl_append]
    change 2 * decode (l.reverse.map (fun d => d == 1)) + (if d == 1 then 1 else 0) =
      Nat.ofDigits 2 (d :: l)
    rw [ht, hb, Nat.ofDigits_cons, Nat.add_comm]

private theorem exists_bits (n : ℕ) : ∃ l : List Bool, decode l = n := by
  refine ⟨(Nat.digits 2 n).reverse.map (fun d => d == 1), ?_⟩
  rw [decode_digits, Nat.ofDigits_digits]
  exact fun d hd => Nat.digits_lt_base (by decide) hd

private theorem not_prime_power {n r : ℕ} (hr : 2 ≤ r)
    (hpow : (2 : ZMod n) ^ n = (r : ZMod n))
    (hc : (r - 2).Coprime n) : ¬ IsPrimePow n := by
  intro hn
  obtain ⟨p, k, hp, hk, hn⟩ := (isPrimePow_nat_iff n).mp hn
  have hp_dvd : p ∣ n := hn ▸ dvd_pow_self p hk.ne'
  let : Fact p.Prime := ⟨hp⟩
  let f := ZMod.castHom hp_dvd (ZMod p)
  have heq : (2 : ZMod p) ^ n = (r : ZMod p) := by
    simpa only [map_pow, map_ofNat, map_natCast] using congrArg f hpow
  rw [← hn, ZMod.pow_card_pow] at heq
  have hzero : ((r - 2 : ℕ) : ZMod p) = 0 := by
    rw [Nat.cast_sub hr, ← heq, Nat.cast_two, sub_self]
  exact (hp.coprime_iff_not_dvd.mp (hc.symm.of_dvd_left hp_dvd))
    ((ZMod.natCast_eq_zero_iff _ _).mp hzero)

private theorem coprime_split {n : ℕ} (hn : 1 < n) (hpow : ¬ IsPrimePow n) :
    ∃ a b : ℕ, 1 < a ∧ 1 < b ∧ a.Coprime b ∧ a * b = n := by
  let p := n.minFac
  let a := p ^ n.factorization p
  let b := n / a
  have hn0 : n ≠ 0 := by omega
  have hn1 : n ≠ 1 := by omega
  have hp : p.Prime := Nat.minFac_prime hn1
  have hp_dvd : p ∣ n := Nat.minFac_dvd n
  have ha : 1 < a := hp.one_lt.trans_le (Nat.le_of_dvd
    (Nat.ordProj_pos n p) (Nat.dvd_ordProj_of_dvd hn0 hp hp_dvd))
  have hab : a * b = n := Nat.ordProj_mul_ordCompl_eq_self n p
  have hb0 : 0 < b := Nat.ordCompl_pos p hn0
  have hb1 : b ≠ 1 := by
    intro hb
    exact hpow ((isPrimePow_nat_iff n).mpr
      ⟨p, n.factorization p, hp, hp.factorization_pos_of_dvd hn0 hp_dvd, by
        simpa only [hb, mul_one] using hab⟩)
  exact ⟨a, b, ha, by omega, (Nat.coprime_ordCompl hp hn0).pow_left _, hab⟩

private theorem mixed_root {n x : ℕ} (hn : 1 < n) (hnOdd : Odd n)
    (hpow : ¬ IsPrimePow n) (hx : x.Coprime n) :
    ∃ y : ℕ, y * y % n = x * x % n ∧
      y % n ≠ x % n ∧ (y % n + x % n) % n ≠ 0 := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := coprime_split hn hpow
  have ha_dvd : a ∣ a * b := dvd_mul_right a b
  have hb_dvd : b ∣ a * b := dvd_mul_left b a
  have odd_of_dvd {d : ℕ} (hd : d ∣ a * b) : Odd d := by
    rw [Nat.odd_iff, ← Nat.two_dvd_ne_zero]
    exact fun h => hnOdd.not_two_dvd_nat (h.trans hd)
  have cast_nonzero {d : ℕ} (hd : 1 < d) (hdiv : d ∣ a * b) :
      (x : ZMod d) ≠ 0 := by
    intro hz
    have hx_dvd := (ZMod.natCast_eq_zero_iff x d).mp hz
    have hg_dvd := Nat.dvd_gcd hx_dvd hdiv
    rw [hx.gcd_eq_one, Nat.dvd_one] at hg_dvd
    omega
  let : NeZero (a * b) := ⟨by omega⟩
  let e := ZMod.chineseRemainder hab
  let u : ZMod (a * b) := x
  let v := e.symm ((x : ZMod a), -(x : ZMod b))
  have hu : e u = ((x : ZMod a), (x : ZMod b)) := map_natCast e x
  have hv : e v = ((x : ZMod a), -(x : ZMod b)) := e.apply_symm_apply _
  have hsq : v * v = u * u := by
    apply e.injective
    rw [map_mul, map_mul, hv, hu]
    exact Prod.ext rfl (neg_mul_neg _ _)
  have hne : v ≠ u := by
    intro h
    have he := congrArg e h
    rw [hv, hu] at he
    exact ZMod.ne_neg_self (odd_of_dvd hb_dvd) (cast_nonzero hb hb_dvd)
      (congrArg Prod.snd he).symm
  have hsum : v + u ≠ 0 := by
    intro h
    have he := congrArg e h
    rw [map_add, map_zero, hv, hu] at he
    exact cast_nonzero ha ha_dvd ((ZMod.add_self_eq_zero_iff_eq_zero
      (odd_of_dvd ha_dvd)).mp (congrArg Prod.fst he))
  refine ⟨v.val, ?_, ?_, ?_⟩
  · apply (ZMod.natCast_eq_natCast_iff' _ _ _).mp
    simpa only [Nat.cast_mul, ZMod.natCast_zmod_val] using hsq
  · intro h
    have he := (ZMod.natCast_eq_natCast_iff' _ _ _).mpr h
    rw [ZMod.natCast_zmod_val] at he
    exact hne he
  · intro h
    have he := (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.dvd_of_mod_eq_zero h)
    rw [Nat.cast_add, ZMod.natCast_mod, ZMod.natCast_mod, ZMod.natCast_zmod_val] at he
    exact hsum he

end RSA2048Proof

open RSA2048Proof

theorem OMA.solution : OMA.R_wpc_one_way_functions_R1_H2_R1.H2 := by
  unfold OMA.R_wpc_one_way_functions_R1_H2_R1.H2
  refine ⟨challengeModulus, rfl, ?_⟩
  have hn : 1 < challengeModulus := by decide +kernel
  have hodd : Odd challengeModulus := by
    rw [Nat.odd_iff]
    decide +kernel
  have hnpp : ¬ IsPrimePow challengeModulus :=
    not_prime_power (by decide +kernel) power_certificate gcd_certificate
  intro x
  dsimp only
  intro hx
  have hunit : (decode x).Coprime challengeModulus := hx.2.2
  obtain ⟨y, hsq, hne, hsum⟩ := mixed_root hn hodd hnpp hunit
  obtain ⟨z, hz⟩ := exists_bits y
  subst y
  exact ⟨z, congrArg (fun r => (Nat.digits 2 r).map (fun d => d == 1)) hsq, hne, hsum⟩
