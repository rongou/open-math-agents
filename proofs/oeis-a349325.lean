import OMAStatements.S_oeis_a349325

namespace OMA.S_oeis_a349325

lemma powersTwo (a b M : ℕ) (hb : a = 0 ∨ b % 3 ≠ 0) :
    ∃ e > M, b ≡ 2^e [MOD 3^a] := by
  cases a with
  | zero => exact ⟨M+1, by omega, by simp [Nat.ModEq, Nat.mod_one]⟩
  | succ a =>
    have h3 : 3 ≤ (3:ℕ)^(a+1) := by
      rw [pow_succ']
      have : 0 < (3:ℕ)^a := by positivity
      omega
    letI : NeZero (3^(a+1) : ℕ) := ⟨by omega⟩
    letI : Fact (1 < (3:ℕ)^(a+1)) := ⟨by omega⟩
    let R := ZMod (3^(a+1))
    letI : Nontrivial R := ZMod.nontrivial _
    have hu : IsUnit (2 : R) := by
      change IsUnit ((2 : ℕ) : ZMod (3^(a+1)))
      exact (ZMod.isUnit_natCast_iff_not_dvd_pow Nat.prime_three (by omega)).2 (by decide)
    have hb' : IsUnit (b : R) := by
      exact (ZMod.isUnit_natCast_iff_not_dvd_pow Nat.prime_three (by omega)).2 (by simp only [Nat.dvd_iff_mod_eq_zero]; omega)
    let u := hu.unit
    have huval : (u : R) = 2 := hu.unit_spec
    have hn : orderOf (- (1 : R)) = 2 := by
      change orderOf (- (1 : ZMod (3^(a+1)))) = 2
      rw [orderOf_neg_one, ZMod.ringChar_zmod_n, if_neg (by omega)]
    have hm : orderOf (- (2 : R)) = 3^a := by
      rw [show (-2:R) = 1+(3:ℕ)*((-1:ℤ):R) by push_cast; ring]
      exact ZMod.orderOf_one_add_mul_prime Nat.prime_three (by decide) (-1) (by decide) a
    have ho : orderOf u = (3^a)*2 := by
      rw [← orderOf_units, huval, show (2:R) = (-2)*(-1) by ring]
      rw [(Commute.all _ _).orderOf_mul_eq_mul_orderOf_of_coprime, hm, hn]
      rw [hm, hn]
      exact (by decide : Nat.Coprime 3 2).pow_left _
    have hc : Fintype.card Rˣ = 3^a*2 := by
      change Fintype.card (ZMod (3^(a+1)))ˣ = _
      rw [ZMod.card_units_eq_totient, Nat.totient_prime_pow_succ Nat.prime_three]
    classical
    have htop : Subgroup.zpowers u = ⊤ := by
      apply Subgroup.eq_top_of_card_eq
      rw [Nat.card_zpowers, Nat.card_eq_fintype_card, ho, hc]
    have hmem : hb'.unit ∈ Submonoid.powers u := by
      rw [mem_powers_iff_mem_zpowers, htop]
      trivial
    obtain ⟨e, he⟩ : ∃ e : ℕ, u^e = hb'.unit := hmem
    let q := e + orderOf u*(M+1)
    have hper : u^(orderOf u*(M+1)) = 1 :=
      (pow_mul u (orderOf u) (M+1)).trans (by simp only [pow_orderOf_eq_one, one_pow])
    have hq : u^q = hb'.unit :=
      (pow_add u e _).trans (by simp only [hper, mul_one, he])
    have hqgt : M < q := by
      have hp := orderOf_pos u
      have hh := Nat.mul_le_mul_right (M+1) hp
      simp only [Nat.one_mul] at hh
      dsimp [q]
      omega
    refine ⟨q, hqgt, (ZMod.natCast_eq_natCast_iff ..).1 ?_⟩
    have hv := congrArg (fun x : Rˣ => (x : R)) hq
    simpa [huval, hb'.unit_spec] using hv.symm

lemma realize (L a b B : ℕ) (hb : a = 0 ∨ b % 3 ≠ 0) :
    ∃ n > B, ∃ q : ℕ, 3^a*n+b = 2^L * 2^q := by
  obtain ⟨e, he, hmod⟩ := powersTwo a b (L+3^a*B+b) hb
  have hbig : 3^a*B+b < 2^e := by
    have hh := Nat.lt_two_pow_self (n := e)
    omega
  obtain ⟨n, hn⟩ := (Nat.modEq_iff_dvd' (show b ≤ 2^e by omega)).1 hmod
  have heq : 3^a*n+b = 2^e := by omega
  have hgt : B < n := by
    by_contra! hh
    have := Nat.mul_le_mul_left (3^a) hh
    omega
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le (show L ≤ e by omega)
  exact ⟨n, hgt, q, by simpa [pow_add] using heq⟩

def orb (n t : ℕ) : ℕ := step^[t] n

lemma orb_succ (n t : ℕ) : orb n (t+1) = step (orb n t) := by
  simp [orb, Function.iterate_succ_apply']

lemma orb_add (n i j : ℕ) : orb n (i+j) = orb (orb n i) j := by
  rw [Nat.add_comm]; exact Function.iterate_add_apply _ _ _ _

lemma step_pow (q : ℕ) : step (2^q) = 2^(q-1) := by
  cases q with
  | zero => simp [step]
  | succ q =>
    rw [pow_succ]
    have hp : 0 < (2:ℕ)^q := by positivity
    unfold step
    rw [if_neg (by omega), if_pos (by omega)]
    simp

lemma orb_pow (q t : ℕ) : orb (2^q) t = 2^(q-t) := by
  induction t with
  | zero => simp [orb]
  | succ t ih => rw [orb_succ, ih, step_pow, show q-t-1 = q-(t+1) by omega]

def pre (n L : ℕ) : Finset ℕ := (Finset.range L).filter (fun t =>
  (orb n t < n ∧ n < orb n (t+1)) ∨ (orb n (t+1) < n ∧ n < orb n t))

lemma end_count {n L q c : ℕ} (hq : orb n L = 2^q) (hlt : 2^q < n)
    (hc : (pre n L).card = c) : {j : ℕ | Crosses n j}.encard = (c : ENat) := by
  have htail (j : ℕ) (hj : L ≤ j) : orb n j < n := by
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hj
    rw [orb_add, hq, orb_pow]
    exact (Nat.pow_le_pow_right (by omega) (by omega)).trans_lt hlt
  have heq : {j : ℕ | Crosses n j} = (pre n L : Set ℕ) := by
    ext t
    change ((orb n t < n ∧ n < orb n (t+1)) ∨ (orb n (t+1) < n ∧ n < orb n t)) ↔ _
    simp only [Finset.mem_coe, pre, Finset.mem_filter, Finset.mem_range]
    constructor
    · intro hcross
      refine ⟨?_, hcross⟩
      by_contra! hL
      have h0 := htail t hL
      have h1 := htail (t+1) (by omega)
      omega
    · exact And.right
  rw [heq, Set.encard_coe_eq_coe_finsetCard, hc]

def inc (A D A' D' : ℕ) : ℕ :=
  if (A < D ∧ D' < A') ∨ (A' < D' ∧ D < A) then 1 else 0

structure Model (L a b c : ℕ) : Prop where
  mod3 : a = 0 ∨ b % 3 ≠ 0
  cert : ∃ M, ∀ n, M < n → 2^L ∣ 3^a*n+b →
    2^L*orb n L = 3^a*n+b ∧ (∀ t ≤ L, 1 < orb n t) ∧ (pre n L).card = c

lemma model_zero : Model 0 0 0 0 := by
  refine ⟨Or.inl rfl, 1, ?_⟩
  intro n hn _
  refine ⟨by simp [orb], ?_, ?_⟩
  · intro t ht
    have : t = 0 := by omega
    simpa [this, orb] using hn
  · rw [pre, Finset.range_zero, Finset.filter_empty, Finset.card_empty]

lemma collatz_expr (x a : ℕ) (hx : 1 < x) (ha : a ≤ 1) (h : 2 ∣ 3^a*x+a) :
    2*step x = 3^a*x+a := by
  unfold step
  rw [if_neg (by omega)]
  interval_cases a <;> norm_num at h ⊢ <;> split <;> omega

lemma cmp {n x A D b : ℕ} (hn : b < n) (hx : D*x = A*n+b) (hD : D ≠ 0)
    (he : A = D → b = 0) : (x < n ↔ A < D) ∧ (n < x ↔ D < A) := by
  rcases lt_trichotomy A D with h | h | h
  · have H := Nat.mul_le_mul_right n (show A+1 ≤ D by omega)
    rw [Nat.add_mul, Nat.one_mul] at H
    have K : D*x < D*n := by omega
    have := lt_of_mul_lt_mul_left K (Nat.zero_le D)
    omega
  · have hh := he h
    have : D*x = D*n := by simpa [hh, h] using hx
    have := Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hD) this
    omega
  · have H := Nat.mul_le_mul_right n (show D+1 ≤ A by omega)
    rw [Nat.add_mul, Nat.one_mul] at H
    have K : D*n < D*x := by omega
    have := lt_of_mul_lt_mul_left K (Nat.zero_le D)
    omega

lemma oddThree (a : ℕ) : (3^a : ℕ) % 2 = 1 := by
  induction a with
  | zero => decide
  | succ a h => rw [pow_succ]; omega

lemma eqPows {L a : ℕ} (h : (3:ℕ)^a = 2^L) : L = 0 := by
  by_contra hn
  obtain ⟨L, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have := oddThree a
  rw [h, pow_succ] at this
  omega

lemma model_step {L a b c d : ℕ} (h : Model L a b c) (hd : d ≤ 1)
    (hz : L = 0 → b = 0) :
    Model (L+1) (a+d) (3^d*b+d*2^L)
       (c+inc (3^a) (2^L) (3^(a+d)) (2^(L+1))) := by
  obtain ⟨hm, M, hM⟩ := h
  have htwo (j : ℕ) : (2^j : ℕ) % 3 ≠ 0 := by
    induction j with
    | zero => decide
    | succ j ih => rw [pow_succ]; omega
  refine ⟨?_, M+b+(3^d*b+d*2^L)+2^(L+1), ?_⟩
  · interval_cases d <;> simp_all
  intro n hn hdiv
  let b' := 3^d*b+d*2^L
  have heq : 3^(a+d)*n+b' = 3^d*(3^a*n+b)+d*2^L := by dsimp [b']; rw [pow_add]; ring
  have hdiv0 : 2^L ∣ 3^a*n+b := by
    have hh : 2^L ∣ 3^d*(3^a*n+b)+d*2^L := by
      rw [← heq]
      exact dvd_trans (by rw [pow_succ]; exact dvd_mul_right _ _) hdiv
    have hh' : 2^L ∣ 3^d*(3^a*n+b) :=
      (Nat.dvd_add_iff_left (dvd_mul_left (2^L) d)).2 hh
    exact ((by decide : Nat.Coprime 2 3).pow L d).dvd_of_dvd_mul_left hh'
  obtain ⟨hx, ht, hc⟩ := hM n (by omega) hdiv0
  have hdnext : 2 ∣ 3^d*orb n L+d := by
    obtain ⟨v, hv⟩ := hdiv
    have he : 2^L*(3^d*orb n L+d) = 2^L*(2*v) := by
      calc
        _ = 3^d*(2^L*orb n L)+d*2^L := by ring
        _ = 3^(a+d)*n+b' := by rw [hx, heq]
        _ = _ := by rw [hv, pow_succ]; ring
    exact ⟨v, Nat.eq_of_mul_eq_mul_left (by positivity) he⟩
  have hx' : (2^(L+1))*orb n (L+1) = 3^(a+d)*n+b' := by
    rw [orb_succ, pow_succ, mul_assoc, collatz_expr _ _ (ht L le_rfl) hd hdnext, heq, ← hx]
    ring
  have cmp0 := cmp (show b < n by omega) hx (by positivity) (fun h => hz (eqPows h))
  have cmp1 := cmp (show b' < n by dsimp [b']; omega) hx' (by positivity) (fun h => by have := eqPows h; omega)
  have ht' : 1 < orb n (L+1) := by
    by_contra! hh
    have hle := Nat.mul_le_mul_left (2^(L+1)) hh
    have hge := Nat.le_mul_of_pos_left n (show 0 < 3^(a+d) by positivity)
    simp only [Nat.mul_one] at hle
    omega
  refine ⟨hx', ?_, ?_⟩
  · intro t htl
    rcases lt_or_eq_of_le htl with hh | rfl
    · exact ht t (by omega)
    · exact ht'
  · unfold pre at hc ⊢
    rw [Finset.range_add_one, Finset.filter_insert]
    split <;> rename_i hcross
    · rw [Finset.card_insert_of_notMem (by simp), hc, inc, if_pos]
      simpa [cmp0.1, cmp0.2, cmp1.1, cmp1.2] using hcross
    · rw [hc, inc, if_neg, Nat.add_zero]
      simpa [cmp0.1, cmp0.2, cmp1.1, cmp1.2] using hcross

lemma ratGrowth (u : ℕ) : 1+(u:ℚ)/2 ≤ (3/2:ℚ)^u := by
  induction u with
  | zero => norm_num
  | succ u ih =>
    rw [pow_succ, Nat.cast_succ]
    have h : (0:ℚ) ≤ u := by positivity
    linarith

lemma aboveExists (L a : ℕ) : ∃ j : ℕ, (2:ℕ)^(L+j) < (3:ℕ)^(a+j) := by
  refine ⟨2*2^L, ?_⟩
  generalize hj : 2*2^L = j
  have hg := ratGrowth j
  have hj' : (j:ℚ) = 2*2^L := by exact_mod_cast hj.symm
  rw [hj'] at hg
  have hp : (0:ℚ) < 2^j := by positivity
  have hb : (1:ℚ) ≤ 3^a := one_le_pow₀ (by norm_num)
  have hlt : (2:ℚ)^L < (3/2:ℚ)^j := by linarith
  rw [div_pow, lt_div_iff₀ hp] at hlt
  rw [pow_add, pow_add]
  exact_mod_cast hlt.trans_le (le_mul_of_one_le_left (by positivity) hb)

lemma below_run {L a b c : ℕ} (h : Model L a b c) (hL : 0 < L) (u : ℕ)
    (hb : ∀ j ≤ u, (3:ℕ)^(a+j) < 2^(L+j)) : ∃ b', Model (L+u) (a+u) b' c := by
  induction u with
  | zero => exact ⟨b, by simpa using h⟩
  | succ u ih =>
    obtain ⟨v, hv⟩ := ih (fun j hj => hb j (by omega))
    have hh := model_step hv (d := 1) (by omega) (by omega)
    have hp : (3:ℕ)^(a+u) < 2^(L+u) := hb u (by omega)
    have hs : (3:ℕ)^(a+u+1) < 2^(L+u+1) := by simpa [Nat.add_assoc] using hb (u+1) (by omega)
    have hi : inc (3^(a+u)) (2^(L+u)) (3^(a+u+1)) (2^(L+u+1)) = 0 := by
      simp [inc, not_lt_of_ge hp.le, not_lt_of_ge hs.le]
    rw [hi, Nat.add_zero] at hh
    exact ⟨_, by simpa [Nat.add_assoc] using hh⟩

lemma model_pair {L a b c : ℕ} (h : Model L a b c) (hL : 0 < L) (hb : (3:ℕ)^a < 2^L) :
    ∃ L' a' b', Model L' a' b' (c+2) ∧ 0 < L' ∧ (3:ℕ)^a' < 2^L' := by
  let P := fun j : ℕ => (2:ℕ)^(L+j) < 3^(a+j)
  have hex : ∃ j, P j := aboveExists L a
  obtain ⟨u, hu⟩ : ∃ u, Nat.find hex = u+1 := by
    apply Nat.exists_eq_succ_of_ne_zero
    intro hh
    have hi := Nat.find_spec hex
    rw [hh] at hi
    have : (2:ℕ)^L < 3^a := by simpa [P] using hi
    omega
  have hall (j : ℕ) (hj : j ≤ u) : (3:ℕ)^(a+j) < 2^(L+j) := by
    have hnot := Nat.find_min hex (show j < Nat.find hex by omega)
    change ¬ (2:ℕ)^(L+j) < 3^(a+j) at hnot
    have hn : (3:ℕ)^(a+j) ≠ 2^(L+j) := fun he => by have := eqPows he; omega
    omega
  obtain ⟨v, hv⟩ := below_run h hL u hall
  have hbelow := hall u (le_refl _)
  have hup : (2:ℕ)^(L+u+1) < 3^(a+u+1) := by
    have hs := Nat.find_spec hex
    rw [hu] at hs
    simpa [P, Nat.add_assoc] using hs
  have ho := model_step hv (d := 1) (by omega) (by omega)
  have ho' : Model (L+u+1) (a+u+1) (3*v+2^(L+u)) (c+1) := by
    simpa [inc, hbelow, hup, pow_one, Nat.one_mul] using ho
  have hdown : (3:ℕ)^(a+u+1) < 2^(L+u+1+1) := by
    rw [pow_succ 3, pow_succ 2, pow_succ 2]
    omega
  have he := model_step ho' (d := 0) (by omega) (by omega)
  simp only [Nat.add_zero, pow_zero, Nat.one_mul, Nat.zero_mul] at he
  have hi : inc (3^(a+u+1)) (2^(L+u+1)) (3^(a+u+1)) (2^(L+u+1+1)) = 1 :=
    if_pos (Or.inr ⟨hdown, hup⟩)
  rw [hi] at he
  exact ⟨L+u+1+1, a+u+1, 3*v+2^(L+u), he, by omega, hdown⟩

lemma model_all (c : ℕ) : ∃ L a b, Model L a b c ∧ 0 < L ∧ (3:ℕ)^a < 2^L := by
  induction c using Nat.twoStepInduction with
  | zero =>
    refine ⟨1, 0, 0, ?_, by decide, by decide⟩
    have h := model_step model_zero (d := 0) (by omega) (fun _ => rfl)
    norm_num [inc] at h
    exact h
  | one =>
    have ho : Model 1 1 1 0 := by
      have h := model_step model_zero (d := 1) (by omega) (fun _ => rfl)
      norm_num [inc] at h
      exact h
    refine ⟨2, 1, 1, ?_, by decide, by decide⟩
    have h := model_step ho (d := 0) (by omega) (by omega)
    norm_num [inc] at h
    exact h
  | more c ih _ =>
    obtain ⟨L,a,b,h,hL,hb⟩ := ih
    exact model_pair h hL hb

end OMA.S_oeis_a349325

open OMA.S_oeis_a349325

theorem OMA.solution : type_of% @OMA.S_oeis_a349325.main := by
  intro k hk
  apply Set.infinite_of_forall_exists_gt
  intro B
  let c := k-1
  have hk' : c+1 = k := by dsimp [c]; omega
  obtain ⟨L, d, b, h, _, hlt⟩ := model_all c
  obtain ⟨hm, M, hM⟩ := h
  obtain ⟨n, hn, q, hq⟩ := realize L d b (B+M+b) hm
  obtain ⟨hx, _, hc⟩ := hM n (by omega) ⟨2^q, hq⟩
  have hr : orb n L = 2^q := Nat.eq_of_mul_eq_mul_left (by positivity) (hx.trans hq)
  have horb : orb n L < n := (cmp (by omega) hx (by positivity) (by omega)).1.2 hlt
  refine ⟨n, ⟨by omega, ?_⟩, by omega⟩
  rw [end_count hr (hr ▸ horb) hc, ← hk']
  simp
