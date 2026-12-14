import OMAStatements.S_oeis_a337828

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8000 in
lemma value33 : (3 : ZMod 238340868278218400452069490327345425338168747863989886273655803021833865056569637704569534049505455002030641952905682156233702652114428330817321467902389394900989279264888104083624146030050010263469285074041048950004846795771906250) ^ 10916521155528861989859582247076883706801608446399956408374541238733648447824507644956802050871053111010075068781250 + 1 = 0 := by
  reduce_mod_char

lemma hit33 (p q n : ℕ) (hp : 1 < p) (hq : 1 < q) (he : 2 * n + 1 = p * q) (hn : 1 ≤ n) (hm : (2*n+1)*n ∣ 3^n+1) : ¬ (type_of% @OMA.S_oeis_a337828.main) := by
  intro h
  have ht : OMA.S_oeis_a337828.IsTerm (2*n+1) := by
    unfold OMA.S_oeis_a337828.IsTerm
    have hh : (2*n+1-1)/2 = n := by omega
    rw [hh]
    exact ⟨by omega, ⟨n, rfl⟩, hm⟩
  have hprime := ((h (2*n+1)).mp ht).1
  rw [he] at hprime
  exact (Nat.not_prime_mul hp.ne' hq.ne') hprime

lemma red33 (m n : ℕ) (h : (3 : ZMod m)^n+1=0) : m ∣ 3^n+1 := by
  apply (ZMod.natCast_eq_zero_iff ..).mp
  push_cast
  exact h

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 8000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a337828.main) := by
  let d : ℕ := 9537872384835476673962795117339142636889789522483995025
  let n := 1250*d*(96*d+1)
  apply hit33 (100*d+1) (2400*d+1) n (by decide +revert) (by decide +revert) (by dsimp [n]; ring) (by decide +revert)
  apply red33
  have he : n = 10916521155528861989859582247076883706801608446399956408374541238733648447824507644956802050871053111010075068781250 := by decide +revert
  have hm : (2*n+1)*n = 238340868278218400452069490327345425338168747863989886273655803021833865056569637704569534049505455002030641952905682156233702652114428330817321467902389394900989279264888104083624146030050010263469285074041048950004846795771906250 := by decide +revert
  rw [hm, he]
  exact value33
