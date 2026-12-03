import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R3_H3_R1

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H3.R3.H3.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H3.R3.H3.R1
-- Credit: @Stackcalw
-- H1 := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →     (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 257) →     n.factorization 257 % 32 = 0 →     padicValNat 2 n % 16 = 8 →     24 ≤ padicValNat 2 n →     3 ∣ n → 5 ∣ n → 7 ∣ n → ¬ 13 ∣ n → ¬ 19 ∣ n → 31 ∣ n →     61 ∣ n → padicValNat 2 n ≤ A
--
-- This step follows from Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H3.R3.H3,
-- already proved by @rodolfoquint (proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H3.R3.H3.lean, PR 47468).
-- Everything before the final theorem is that proof (credit @rodolfoquint and the sources it names),
-- copied with its last theorem renamed OMAParent.parentSolution; only the final theorem is new.

/-!
A unitary-perfect number with 257 as its unique repeated odd prime satisfies a
multiplicative balance. Once its exponent of 2 is at least 24, the simple-prime
abundancy must lie in a small interval below 2. A finite tree of successor
divisibility constraints exhausts the prime sets allowed by this branch.

CurioSAI Lab, parton69, Codex, gpt-6.2-astra. The proof specializes the group's
published threshold-24 calculation. It uses the registered factor-balance
identities, the path estimate from the fixed-core argument of SlipstreamAI,
and the branch isolated by Tomabana in the parent reduction.
-/

namespace OMA.UnitarySearch

/-- Enumerate p-powers up to both an absolute size limit and an exponent limit. -/
def cappedPowers (p hi cap : ℕ) : List ℕ :=
  (List.range (min cap (Nat.log p hi) + 1)).map (p ^ ·)

theorem cappedPowers_complete {p hi cap e : ℕ} (hp : 1 < p)
    (he : e ≤ cap) (hu : p^e ≤ hi) : p^e ∈ cappedPowers p hi cap := by
  exact List.mem_map.mpr ⟨e,List.mem_range.mpr (Nat.lt_succ_of_le
    (le_min he (Nat.le_log_of_pow_le hp hu))),rfl⟩

def smoothCapped (cap : ℕ → ℕ) : List ℕ → ℕ → List ℕ
  | [], _ => [1]
  | p :: ps, hi => (cappedPowers p hi (cap p)).flatMap fun u =>
      (smoothCapped cap ps (hi / u)).map (u * ·)

theorem smoothCapped_complete {F : List ℕ} {cap : ℕ → ℕ} {x hi : ℕ}
    (hx : 0 < x) (hu : x ≤ hi) (hs : ∀ p, p.Prime → p ∣ x → p ∈ F)
    (hc : ∀ p ∈ F, x.factorization p ≤ cap p) : x ∈ smoothCapped cap F hi := by
  induction F generalizing x hi with
  | nil =>
      have hx1 : x=1 := by
        by_contra h
        obtain ⟨p,hp,hpx⟩ := Nat.exists_prime_and_dvd h
        simpa using hs p hp hpx
      simp [smoothCapped,hx1]
  | cons p ps ih =>
      let u := p ^ x.factorization p
      let v := x / u
      have huv : u*v=x := Nat.ordProj_mul_ordCompl_eq_self x p
      have hv : 0<v := Nat.ordCompl_pos p hx.ne'
      have hvx : v ∣ x := Nat.ordCompl_dvd x p
      have hsup (r : ℕ) (hr : r.Prime) (hrv : r ∣ v) : r ∈ ps := by
        rcases List.mem_cons.mp (hs r hr (hrv.trans hvx)) with he | h
        · subst r
          exact (Nat.not_dvd_ordCompl hr hx.ne' hrv).elim
        · exact h
      have hu1 : 0<u := Nat.ordProj_pos x p
      have hub : u ≤ hi := (Nat.ordProj_le p hx.ne').trans hu
      have hmem : u ∈ cappedPowers p hi (cap p) := by
        by_cases hp : p.Prime
        · exact cappedPowers_complete hp.one_lt (hc p (by simp)) hub
        · have he : x.factorization p = 0 := Nat.factorization_eq_zero_of_not_prime _ hp
          exact List.mem_map.mpr ⟨0, List.mem_range.mpr (by omega),by simp [u,he]⟩
      refine List.mem_flatMap.mpr ⟨u,hmem,List.mem_map.mpr ⟨v,ih hv ?_ hsup ?_,huv⟩⟩
      · exact (Nat.le_div_iff_mul_le hu1).mpr (by simpa [mul_comm,huv] using hu)
      · intro r hr
        exact ((Nat.factorization_le_iff_dvd hv.ne' hx.ne').mpr hvx r).trans
          (hc r (List.mem_cons_of_mem p hr))

end OMA.UnitarySearch

/- Tail estimate for roots of successor chains whose prime support is contained in {2,z}. -/
namespace OMA.UnitaryForest

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (zleaf_bound B_nonneg tail_bound)

def B (p : ℕ) : ℚ := ((p : ℚ) + 1) / (p - 1)

theorem pure_tail {z N J : ℕ} (hz : 4 ≤ z) (hN : 4 ≤ N) (hJ : 1 ≤ J) (L : Finset ℕ)
    (hge : ∀ q ∈ L, N ≤ q)
    (hl : ∀ q ∈ L, ∃ k j : ℕ, 1 ≤ k ∧ q + 1 = 2^k * z^j) :
    ∏ q ∈ L, B q ≤ (((N : ℚ) + 1) / (N - 3))^J * ((z : ℚ)^J / (z^J - 3)) := by
  classical
  choose! K E hK hKE using hl
  let S := L.filter (fun q => E q < J)
  let T := L.filter (fun q => ¬ E q < J)
  have hnonneg (q : ℕ) (hq : q ∈ L) : 0 ≤ B q :=
    B_nonneg (by have := hge q hq; omega)
  have hNq : (4 : ℚ) ≤ N := by exact_mod_cast hN
  have hT : ∏ q ∈ T, B q ≤ (z : ℚ)^J / (z^J - 3) := by
    apply zleaf_bound hz J hJ
    intro q hq
    obtain ⟨hqL,he⟩ := Finset.mem_filter.mp hq
    exact ⟨K q, E q, hK q hqL, by omega, hKE q hqL⟩
  have hS : ∏ q ∈ S, B q ≤ (((N : ℚ) + 1) / (N - 3))^J := by
    rw [← Finset.prod_fiberwise_of_maps_to (g := E) (t := Finset.range J)
       (fun x hx => Finset.mem_range.mpr (Finset.mem_filter.mp hx).2)]
    calc _ ≤ ∏ _j ∈ Finset.range J, (((N : ℚ) + 1) / (N - 3)) := by
          apply Finset.prod_le_prod
          · intro j hj
            apply Finset.prod_nonneg
            intro p hp
            exact hnonneg p (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
          · intro j hj
            apply tail_bound _ _ N rfl hN
            · intro p hp
              exact hge p (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
            · intro p hp q hq hpq
              obtain ⟨hpS,hpj⟩ := Finset.mem_filter.mp hp
              obtain ⟨hqS,hqj⟩ := Finset.mem_filter.mp hq
              have h1 := hKE p (Finset.mem_filter.mp hpS).1
              have h2 := hKE q (Finset.mem_filter.mp hqS).1
              rw [hpj] at h1
              rw [hqj] at h2
              have hk : K p < K q := by
                by_contra! h
                have := Nat.mul_le_mul_right (z^j) (Nat.pow_le_pow_right (by decide : 0 < 2) h)
                omega
              have hh := Nat.mul_le_mul_right (z^j)
                (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.succ_le_of_lt hk))
              rw [pow_succ, mul_right_comm, ← h1] at hh
              omega
         _ = _ := by rw [Finset.prod_const, Finset.card_range]
  rw [← Finset.prod_filter_mul_prod_filter_not L (fun q => E q < J)]
  exact mul_le_mul hS hT (Finset.prod_nonneg fun p hp => hnonneg p (Finset.mem_filter.mp hp).1)
    (pow_nonneg (div_nonneg (by linarith) (by linarith)) _)

end OMA.UnitaryForest

/- Weighted successor-forest estimates. The path charging argument adapts the finite-state
procedure of @SlipstreamAI (#40220) to an unbounded exponent at the exceptional odd prime. -/
namespace OMA.UnitaryForest
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (path_bound exists_child two_mul_le B_step B_anti B_nonneg one_add_le_B
   two_pow_mul_pow_of_odd_primes_eq)

def weight (p : ℕ) : ℚ := 1 + 1/(p : ℚ)
def opens (X : List ℕ) : List ℕ := X.filter (fun c => X.all fun q => (q+1)%c != 0)
def score (X : List ℕ) : ℚ := (X.map weight).prod

structure Ctx (P : Finset ℕ) (z : ℕ) : Prop where
  hz : z.Prime
  big : 4 ≤ z
  primes : ∀ p ∈ P, p.Prime ∧ p ≠ 2
  close : ∀ c, c.Prime → c ≠ 2 → c ≠ z → ∀ p ∈ P, c ∣ p+1 → c ∈ P
  unique : ∀ c, c.Prime → c ≠ 2 → c ≠ z → ∀ p ∈ P, ∀ q ∈ P, c ∣ p+1 → c ∣ q+1 → p=q
  square : ∀ c, c.Prime → c ≠ 2 → c ≠ z → ∀ p ∈ P, ¬ c*c ∣ p+1

structure St (P : Finset ℕ) (X : List ℕ) (N : ℕ) : Prop where
  subset : ∀ p ∈ X, p ∈ P
  nd : X.Nodup
  complete : ∀ p ∈ P, p<N → p ∈ X

theorem open_of_child {P : Finset ℕ} {z N : ℕ} (C : Ctx P z) {X : List ℕ}
    (S : St P X N) {c p : ℕ} (hcx : c ∈ X) (hc : c.Prime) (hc2 : c ≠ 2) (hcz : c ≠ z)
    (hp : p ∈ P) (hpx : p ∉ X) (hd : c ∣ p+1) : c ∈ opens X := by
  apply List.mem_filter.mpr
  refine ⟨hcx, List.all_eq_true.mpr ?_⟩
  intro q hq
  simp only [bne_iff_ne]
  exact fun h => hpx ((C.unique c hc hc2 hcz p hp q (S.subset q hq) hd
    (Nat.dvd_of_mod_eq_zero h)) ▸ hq)

theorem rem_bound {P : Finset ℕ} {z N J : ℕ} (C : Ctx P z) {X : List ℕ}
    (S : St P X N) (hN : 4 ≤ N) (hJ : 1 ≤ J) :
    ∏ p ∈ P.filter (fun p => p ∉ X), weight p ≤
      B N ^ (opens X).length * ((((N : ℚ)+1)/(N-3))^J * ((z : ℚ)^J/(z^J-3))) := by
  classical
  obtain ⟨g,hg⟩ := exists_child ({z} : Finset ℕ)
  let Q := P.filter (fun p => p ∉ X)
  have inP {q : ℕ} (hq : q ∈ Q) := (Finset.mem_filter.mp hq).1
  have outX {q : ℕ} (hq : q ∈ Q) := (Finset.mem_filter.mp hq).2
  have bigQ {q : ℕ} (hq : q ∈ Q) : N ≤ q := by
    by_contra! h
    exact outX hq (S.complete _ (inP hq) h)
  have child {p : ℕ} (hp : p ∈ Q) (h1 : g p ≠ 1) :
      (g p).Prime ∧ g p ≠ 2 ∧ g p ≠ z ∧ g p ∈ P ∧ 2*g p ≤ p+1 := by
    obtain ⟨hc,h2,hz⟩ := (hg p).2.2.1 h1
    have hz' : g p ≠ z := fun h => hz (Finset.mem_singleton.mpr h)
    exact ⟨hc,h2,hz', C.close _ hc h2 hz' _ (inP hp) (hg p).1,
      two_mul_le hc h2 (C.primes _ (inP hp)).1 (C.primes _ (inP hp)).2 (hg p).1⟩
  have nonone {p : ℕ} (hp : g p ∈ Q) : g p ≠ 1 := (C.primes _ (inP hp)).1.ne_one
  have path := path_bound g B Q.card Q rfl
    (fun q hq => (C.primes q (inP hq)).1.pos)
    (fun q hq hgp => by have hc := child hq (nonone hgp); have := hc.1.two_le; omega)
    (fun p hp q hq hgp he => by
      obtain ⟨hc,h2,hz,-⟩ := child hp (nonone hgp)
      exact C.unique _ hc h2 hz _ (inP hp) _ (inP hq) (hg p).1 (he ▸ (hg q).1))
    (fun q hq => one_add_le_B (C.primes _ (inP hq)).1.two_le)
    (fun q hq hgp => by
      obtain ⟨hc,-,-,-,h2⟩ := child hq (nonone hgp)
      exact B_step hc.two_le h2)
  let R := Q.filter (fun q => g q ∉ Q)
  let A := R.filter (fun q => g q ≠ 1)
  let F := R.filter (fun q => ¬g q ≠ 1)
  have inQ {q : ℕ} (hq : q ∈ R) := (Finset.mem_filter.mp hq).1
  have childOpen {q : ℕ} (hq : q ∈ A) : g q ∈ opens X := by
    obtain ⟨hr,h1⟩ := Finset.mem_filter.mp hq
    have hqQ := inQ hr
    obtain ⟨hc,h2,hz,hp,-⟩ := child hqQ h1
    have hx : g q ∈ X := by
      by_contra h
      exact (Finset.mem_filter.mp hr).2 (Finset.mem_filter.mpr ⟨hp,h⟩)
    exact open_of_child C S hx hc h2 hz (inP hqQ) (outX hqQ) (hg q).1
  have hcard : A.card ≤ (opens X).length := by
    apply (Finset.card_le_card_of_injOn g (t := (opens X).toFinset) ?_ ?_).trans
      (List.toFinset_card_le _)
    · intro q hq
      exact List.mem_toFinset.mpr (childOpen hq)
    · intro p hp q hq he
      obtain ⟨hpR,h1⟩ := Finset.mem_filter.mp hp
      obtain ⟨hqR,-⟩ := Finset.mem_filter.mp hq
      obtain ⟨hc,h2,hz,-⟩ := child (inQ hpR) h1
      exact C.unique _ hc h2 hz _ (inP (inQ hpR)) _ (inP (inQ hqR)) (hg p).1 (he ▸ (hg q).1)
  have hBN : 1 ≤ B N := by
    have : (4 : ℚ) ≤ N := by exact_mod_cast hN
    rw [B,le_div_iff₀ (by linarith)]
    linarith
  have hA : ∏ q ∈ A, B q ≤ B N^(opens X).length := by
    refine le_trans ?_ (pow_le_pow_right₀ hBN hcard)
    rw [← Finset.prod_const]
    apply Finset.prod_le_prod
    · intro q hq
      exact B_nonneg (C.primes _ (inP (inQ (Finset.mem_filter.mp hq).1))).1.pos
    · intro q hq
      exact B_anti (by omega) (bigQ (inQ (Finset.mem_filter.mp hq).1))
  have hF := pure_tail C.big hN hJ F (fun q hq => bigQ (inQ (Finset.mem_filter.mp hq).1)) (by
    intro q hq
    obtain ⟨hqR,h1⟩ := Finset.mem_filter.mp hq
    obtain ⟨k,j,he⟩ := two_pow_mul_pow_of_odd_primes_eq (z:=z) (M:=q+1) (by omega)
      (fun c hc hc2 hd => Finset.mem_singleton.mp ((hg q).2.1 (not_not.mp h1) c hc hc2 hd))
    refine ⟨k,j,?_,he⟩
    by_contra! h
    have hk : k=0 := by omega
    rw [hk,pow_zero,one_mul] at he
    have hodd := (C.primes _ (inP (inQ hqR))).1.odd_of_ne_two (C.primes _ (inP (inQ hqR))).2
    have hzo := (C.hz.odd_of_ne_two (by have := C.big; omega)).pow (n:=j)
    obtain ⟨u,hu⟩ := hodd
    obtain ⟨v,hv⟩ := hzo
    omega)
  apply path.trans
  change ∏ q ∈ R, B q ≤ _
  rw [← Finset.prod_filter_mul_prod_filter_not R (fun q => g q ≠ 1)]
  exact mul_le_mul hA hF (Finset.prod_nonneg fun q hq =>
    B_nonneg (C.primes _ (inP (inQ (Finset.mem_filter.mp hq).1))).1.pos)
    (pow_nonneg (zero_le_one.trans hBN) _)

theorem split_score {P : Finset ℕ} {X : List ℕ} {N : ℕ} (S : St P X N) :
    (∏ p ∈ P, weight p) = score X * ∏ p ∈ P.filter (fun p => p ∉ X), weight p := by
  have e : P.filter (fun p => p ∈ X) = X.toFinset := by
    ext p
    exact ⟨fun h => List.mem_toFinset.mpr (Finset.mem_filter.mp h).2,
      fun h => Finset.mem_filter.mpr ⟨S.subset _ (List.mem_toFinset.mp h),List.mem_toFinset.mp h⟩⟩
  rw [← Finset.prod_filter_mul_prod_filter_not P (fun p => p ∈ X), e, List.prod_toFinset _ S.nd]
  rfl

end OMA.UnitaryForest

/- A finite certificate for successor-chain exclusions. Computational checks are kernel reductions. -/
namespace OMA.UnitaryForest
open OMA.UnitarySearch (smoothCapped smoothCapped_complete)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (two_mul_le)

def winOk (z : ℕ) (eligible : ℕ → Bool) (X : List ℕ) (N U : ℕ) : Bool :=
  decide (U < 2*N) && (smoothCapped (fun p => if p=2 ∨ p=z then Nat.log 2 U else 1)
    (2::z::opens X) U).all (fun d =>
      let p := d-1
      p<N || U≤p || p ∈ X || !eligible p || p.minFac != p)

theorem window {z N U : ℕ} {P : Finset ℕ} (C : Ctx P z) {eligible : ℕ → Bool}
    (had : ∀ p ∈ P, eligible p = true) {X : List ℕ} (S : St P X N)
    (h : winOk z eligible X N U = true) : St P X U := by
  refine ⟨S.subset,S.nd,?_⟩
  intro p hp hpU
  by_contra hx
  simp only [winOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨hU,h⟩ := h
  have support {c : ℕ} (hc : c.Prime) (hd : c ∣ p+1) :
      c ∈ 2::z::opens X := by
    by_cases hc2 : c=2
    · simp [hc2]
    by_cases hcz : c=z
    · simp [hcz]
    have hcp := C.close c hc hc2 hcz p hp hd
    have hd2 := two_mul_le hc hc2 (C.primes p hp).1 (C.primes p hp).2 hd
    have hcx := S.complete _ hcp (by omega)
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (open_of_child C S hcx hc hc2 hcz hp hx hd))
  have he : ∀ c ∈ 2::z::opens X, (p+1).factorization c ≤
      if c=2 ∨ c=z then Nat.log 2 U else 1 := by
    intro c _
    split_ifs with hs
    · have hcp : c.Prime := by rcases hs with rfl | rfl <;> first | exact Nat.prime_two | exact C.hz
      apply Nat.le_log_of_pow_le (by decide)
      exact (Nat.pow_le_pow_left hcp.two_le _).trans
        ((Nat.ordProj_le c (by omega : p+1 ≠ 0)).trans (by omega))
    · by_cases hcp : c.Prime
      · by_contra! hbad
        have h2 := (hcp.pow_dvd_iff_le_factorization (by omega : p+1 ≠ 0)).mpr
          (by omega : 2 ≤ (p+1).factorization c)
        exact C.square c hcp (fun e => hs (Or.inl e)) (fun e => hs (Or.inr e)) _ hp
          (by simpa [pow_two] using h2)
      · simp [Nat.factorization_eq_zero_of_not_prime _ hcp]
  have check := h (p+1) (smoothCapped_complete (by omega) (by omega) (fun _ => support) he)
  have hn : ¬p<N := fun h => hx (S.complete p hp h)
  simp [hn, Nat.not_le_of_lt hpU, hx, had p hp, (C.primes p hp).1.minFac_eq] at check

def lowOk (z : ℕ) (K : ℚ) (X : List ℕ) (N J : ℕ) : Bool :=
  decide (4 ≤ N ∧ 1 ≤ J ∧ K * score X * (B N ^ (opens X).length *
    ((((N : ℚ)+1)/(N-3))^J * ((z : ℚ)^J/(z^J-3)))) < 2)

theorem low {z N J : ℕ} {P : Finset ℕ} (C : Ctx P z) {K : ℚ} (hK : 0 ≤ K)
    (hlo : 2 ≤ K * ∏ p ∈ P, weight p) {X : List ℕ} (S : St P X N)
    (h : lowOk z K X N J = true) : False := by
  obtain ⟨hN,hJ,ht⟩ := of_decide_eq_true h
  rw [split_score S, ← mul_assoc] at hlo
  have hs : 0 ≤ score X := by
    apply List.prod_nonneg
    intro p hp
    obtain ⟨x,-,rfl⟩ := List.mem_map.mp hp
    unfold weight
    positivity
  exact (not_lt_of_ge (hlo.trans (mul_le_mul_of_nonneg_left (rem_bound C S hN hJ)
    (mul_nonneg hK hs)))) ht

def jumpOk (X : List ℕ) (U : ℕ) : Bool := decide (2 ≤ U ∧ 2 ≤ score X * weight (U-1))

theorem jump {P : Finset ℕ} {z N U : ℕ} (C : Ctx P z) (hi : ∏ p ∈ P, weight p < 2)
    {X : List ℕ} (S : St P X N) (h : jumpOk X U = true) : St P X U := by
  refine ⟨S.subset,S.nd,?_⟩
  intro p hp hpU
  by_contra hx
  obtain ⟨hU,hj⟩ := of_decide_eq_true h
  have hpos : (0 : ℚ) < p := by exact_mod_cast (C.primes p hp).1.pos
  have hle : (p : ℚ) ≤ (U-1 : ℕ) := by exact_mod_cast (by omega : p ≤ U-1)
  have hwp : weight (U-1) ≤ weight p := by
    unfold weight
    gcongr
  have hs : 0 ≤ score X := by
    apply List.prod_nonneg
    intro v hv
    obtain ⟨x,-,rfl⟩ := List.mem_map.mp hv
    unfold weight
    positivity
  have hsub : insert p X.toFinset ⊆ P :=
    Finset.insert_subset hp (fun q hq => S.subset q (List.mem_toFinset.mp hq))
  have hball : (∏ q ∈ insert p X.toFinset, weight q) ≤ ∏ q ∈ P, weight q :=
    Finset.prod_le_prod_of_subset_of_one_le hsub (fun i _ => by unfold weight; positivity)
      (fun i _ _ => by unfold weight; exact le_add_of_nonneg_right (by positivity))
  rw [Finset.prod_insert (fun h => hx (List.mem_toFinset.mp h)), List.prod_toFinset _ S.nd,mul_comm] at hball
  exact (not_lt_of_ge ((hj.trans (mul_le_mul_of_nonneg_left hwp hs)).trans hball)) hi

end OMA.UnitaryForest

/- Proof combinators for separately checking branches of a finite successor certificate. -/
namespace OMA.UnitaryForest

def Impossible (z : ℕ) (K : ℚ) (eligible : ℕ → Bool) (X : List ℕ) (N : ℕ) : Prop :=
  ∀ P : Finset ℕ, Ctx P z → 0 ≤ K → 2 ≤ K * ∏ p ∈ P, weight p →
    (∏ p ∈ P, weight p) < 2 → (∀ p ∈ P, eligible p = true) → St P X N → False

namespace Impossible
variable {z N U J : ℕ} {K : ℚ} {eligible : ℕ → Bool} {X : List ℕ}

theorem stop (J : ℕ) (h : lowOk z K X N J = true) : Impossible z K eligible X N :=
  fun _ C hK hlo _ _ S => low C hK hlo S h

theorem move (U : ℕ) (h : jumpOk X U = true) (t : Impossible z K eligible X U) :
    Impossible z K eligible X N := fun P C hK hlo hi had S => t P C hK hlo hi had (jump C hi S h)

theorem skip (U : ℕ) (h : winOk z eligible X N U = true) (t : Impossible z K eligible X U) :
    Impossible z K eligible X N := fun P C hK hlo hi had S => t P C hK hlo hi had (window C had S h)

theorem cases (h : N ∉ X) (yes : Impossible z K eligible (N::X) (N+1))
    (no : Impossible z K eligible X (N+1)) : Impossible z K eligible X N := by
  intro P C hK hlo hi had S
  by_cases hm : N∈P
  · apply yes P C hK hlo hi had
    refine ⟨fun p hp => ?_,List.nodup_cons.mpr ⟨h,S.nd⟩, fun q hq hN => ?_⟩
    · rcases List.mem_cons.mp hp with rfl | hq
      · exact hm
      · exact S.subset _ hq
    · by_cases e : q=N
      · simp [e]
      · exact List.mem_cons_of_mem _ (S.complete _ hq (by omega))
  · apply no P C hK hlo hi had
    refine ⟨S.subset,S.nd,fun q hq hN => S.complete q hq ?_⟩
    have : q≠N := fun h => hm (h ▸ hq)
    omega

end Impossible
end OMA.UnitaryForest

/- The prime components of a unitary perfect number furnish a weighted successor forest. -/
namespace OMA.UnitaryForest

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one facts)

abbrev simple (n z : ℕ) := (n.primeFactors.erase 2).filter (fun p => ¬p∈({z} : Finset ℕ))

set_option maxRecDepth 4096 in
theorem prepare {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=257)
    (hm : 24 ≤ padicValNat 2 n) :
    Ctx (simple n 257) 257 ∧
    2 ≤ (65537/65536 : ℚ) * ∏ p ∈ simple n 257, weight p ∧
    (∏ p ∈ simple n 257, weight p) < 2 := by
  have hz : Nat.Prime 257 := by norm_num
  have hn0 := hn.2.ne'
  have he : 2 ≤ n.factorization 257 := (hz.pow_dvd_iff_le_factorization hn0).mp ((hs 257).mpr rfl).2.2
  have hzpf : 257 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨hz,Nat.dvd_of_factorization_pos (by omega),hn0⟩
  have hs1 (p : ℕ) (hp : p∈n.primeFactors) (hp2 : p≠2) (hpz : p≠257) : n.factorization p=1 := by
    have hpr := Nat.prime_of_mem_primeFactors hp
    have hpos := hpr.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hp)
    have h2 : ¬2≤n.factorization p := fun h => hpz ((hs p).mp
      ⟨hpr,hp2,(hpr.pow_dvd_iff_le_factorization hn0).mpr h⟩)
    omega
  obtain ⟨hp,bal⟩ := kernel_balance_one hn hzpf (by decide) hs1
  have hK (c : ℕ) (hc : c.Prime) (hd : c ∣ 257^n.factorization 257) : c ∈ ({257} : Finset ℕ) :=
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨mem,_,un,_,_,sq,_,_⟩ := facts hp hK bal
  have C : Ctx (simple n 257) 257 := ⟨hz,by decide,hp,
    fun c hc h2 hz => mem c hc h2 (by simpa using hz),
    fun c hc h2 hz => un c hc h2 (by simpa using hz),
    fun c hc h2 hz => sq c hc h2 (by simpa using hz)⟩
  refine ⟨C,?_⟩
  let m := n.factorization 2
  let e := n.factorization 257
  have hm' : 24 ≤ m := by simpa [m,Nat.factorization_def n Nat.prime_two] using hm
  have small : 0 < (∏ p ∈ simple n 257, (p:ℚ)) :=
    Finset.prod_pos fun p h => by exact_mod_cast (C.primes p h).1.pos
  have weight_form : (∏ p ∈ simple n 257, weight p) =
      (∏ p ∈ simple n 257, ((p:ℚ)+1)) / (∏ p ∈ simple n 257, (p:ℚ)) := by
    rw [← Finset.prod_div_distrib]
    apply Finset.prod_congr rfl
    intro p hp
    have hp0 : (p:ℚ) ≠ 0 := by exact_mod_cast (C.primes p hp).1.ne_zero
    unfold weight
    field_simp
  have hq := congrArg (Nat.cast : ℕ → ℚ) bal
  push_cast at hq
  change ((2:ℚ)^m+1)*(1+257^e)*(∏ p ∈ simple n 257, ((p:ℚ)+1)) =
    2^(m+1)*257^e*(∏ p ∈ simple n 257, (p:ℚ)) at hq
  have hbal : (1+1/(2:ℚ)^m)*(1+1/(257:ℚ)^e)*(∏ p ∈ simple n 257, weight p) = 2 := by
    rw [weight_form]
    field_simp
    rw [pow_succ] at hq
    linarith only [hq]
  have hpProd : 0 < ∏ p ∈ simple n 257, weight p := Finset.prod_pos fun _ _ => by unfold weight; positivity
  have s2 : 1 + 1 / (2:ℚ)^m ≤ 1 + 1 / 2^24 := by
    gcongr
    norm_num
  have sz : 1 + 1 / (257:ℚ)^e ≤ 1 + 1 / 257^2 := by
    gcongr
    norm_num
  have u : (1+1/(2:ℚ)^m)*(1+1/(257:ℚ)^e) ≤ 65537/65536 :=
    (mul_le_mul s2 sz (by positivity) (by positivity)).trans (by norm_num)
  have v : 1 < (1+1/(2:ℚ)^m)*(1+1/(257:ℚ)^e) := by
    have x : 0 < 1/(2:ℚ)^m := by positivity
    have y : 0 < 1/(257:ℚ)^e := by positivity
    nlinarith [mul_pos x y]
  exact ⟨hbal.symm.le.trans (mul_le_mul_of_nonneg_right u hpProd.le), by
    simpa only [one_mul,hbal] using (mul_lt_mul_of_pos_right v hpProd)⟩

end OMA.UnitaryForest

namespace OMA.UnitaryForest
theorem allowed {P : Finset ℕ} (C : Ctx P 257) (h5 : 5∈P) :
    ∀ p ∈ P, (decide (p≤5) || decide (p%3=1)) = true := by
  intro p hp
  by_cases h : p ≤ 5
  · simp [h]
  have h3 : ¬3 ∣ p := fun hd => by
    have := ((C.primes _ hp).1.dvd_iff_eq (by decide : 3 ≠ 1)).mp hd
    omega
  have no : ¬3 ∣ p+1 := fun hd => by
    have := C.unique 3 Nat.prime_three (by decide) (by decide) p hp 5 h5 hd (by decide)
    omega
  have hp3 : p%3=1 := by omega
  simp [hp3]

end OMA.UnitaryForest

namespace OMA.UnitaryForest.none
private abbrev I := Impossible 257 (65537/65536) (fun p => p≤5 || p%3=1)
set_option maxRecDepth 16384 in
section
set_option maxHeartbeats 2000000 in
section
private theorem s0 : I [2503, 1783, 487, 313, 223, 157, 127, 79, 61, 31, 3, 5, 7] 4111 := Impossible.stop 2 (by decide +kernel)
private theorem s1 : I [2503, 1783, 487, 313, 223, 157, 127, 79, 61, 31, 3, 5, 7] 2504 := Impossible.skip 4111 (by decide +kernel) s0
private theorem s2 : I [1783, 487, 313, 223, 157, 127, 79, 61, 31, 3, 5, 7] 4111 := Impossible.stop 2 (by decide +kernel)
private theorem s3 : I [1783, 487, 313, 223, 157, 127, 79, 61, 31, 3, 5, 7] 2504 := Impossible.skip 4111 (by decide +kernel) s2
private theorem s4 : I [1783, 487, 313, 223, 157, 127, 79, 61, 31, 3, 5, 7] 2503 := Impossible.cases (by decide +kernel) s1 s3
private theorem s5 : I [1783, 487, 313, 223, 157, 127, 79, 61, 31, 3, 5, 7] 1784 := Impossible.skip 2503 (by decide +kernel) s4
private theorem s6 : I [2503, 487, 313, 223, 157, 127, 79, 61, 31, 3, 5, 7] 4111 := Impossible.stop 2 (by decide +kernel)
private theorem s7 : I [2503, 487, 313, 223, 157, 127, 79, 61, 31, 3, 5, 7] 2504 := Impossible.skip 4111 (by decide +kernel) s6
private theorem s8 : I [487, 313, 223, 157, 127, 79, 61, 31, 3, 5, 7] 4111 := Impossible.stop 2 (by decide +kernel)
private theorem s9 : I [487, 313, 223, 157, 127, 79, 61, 31, 3, 5, 7] 2504 := Impossible.skip 4111 (by decide +kernel) s8
private theorem s10 : I [487, 313, 223, 157, 127, 79, 61, 31, 3, 5, 7] 2503 := Impossible.cases (by decide +kernel) s7 s9
private theorem s11 : I [487, 313, 223, 157, 127, 79, 61, 31, 3, 5, 7] 1784 := Impossible.skip 2503 (by decide +kernel) s10
private theorem s12 : I [487, 313, 223, 157, 127, 79, 61, 31, 3, 5, 7] 1783 := Impossible.cases (by decide +kernel) s5 s11
private theorem s13 : I [487, 313, 223, 157, 127, 79, 61, 31, 3, 5, 7] 975 := Impossible.skip 1783 (by decide +kernel) s12
private theorem s14 : I [487, 313, 223, 157, 127, 79, 61, 31, 3, 5, 7] 488 := Impossible.skip 975 (by decide +kernel) s13
private theorem s15 : I [2503, 1951, 1783, 313, 223, 157, 127, 79, 61, 31, 3, 5, 7] 4111 := Impossible.stop 2 (by decide +kernel)
private theorem s16 : I [2503, 1951, 1783, 313, 223, 157, 127, 79, 61, 31, 3, 5, 7] 2504 := Impossible.skip 4111 (by decide +kernel) s15
private theorem s17 : I [1951, 1783, 313, 223, 157, 127, 79, 61, 31, 3, 5, 7] 4111 := Impossible.stop 2 (by decide +kernel)
private theorem s18 : I [1951, 1783, 313, 223, 157, 127, 79, 61, 31, 3, 5, 7] 2504 := Impossible.skip 4111 (by decide +kernel) s17
private theorem s19 : I [1951, 1783, 313, 223, 157, 127, 79, 61, 31, 3, 5, 7] 2503 := Impossible.cases (by decide +kernel) s16 s18
private theorem s20 : I [1951, 1783, 313, 223, 157, 127, 79, 61, 31, 3, 5, 7] 1952 := Impossible.skip 2503 (by decide +kernel) s19
private theorem s21 : I [1783, 313, 223, 157, 127, 79, 61, 31, 3, 5, 7] 2503 := Impossible.stop 2 (by decide +kernel)
private theorem s22 : I [1783, 313, 223, 157, 127, 79, 61, 31, 3, 5, 7] 1952 := Impossible.skip 2503 (by decide +kernel) s21
private theorem s23 : I [1783, 313, 223, 157, 127, 79, 61, 31, 3, 5, 7] 1951 := Impossible.cases (by decide +kernel) s20 s22
private theorem s24 : I [1783, 313, 223, 157, 127, 79, 61, 31, 3, 5, 7] 1784 := Impossible.skip 1951 (by decide +kernel) s23
private theorem s25 : I [1951, 313, 223, 157, 127, 79, 61, 31, 3, 5, 7] 2503 := Impossible.stop 2 (by decide +kernel)
private theorem s26 : I [1951, 313, 223, 157, 127, 79, 61, 31, 3, 5, 7] 1952 := Impossible.skip 2503 (by decide +kernel) s25
private theorem s27 : I [313, 223, 157, 127, 79, 61, 31, 3, 5, 7] 2503 := Impossible.stop 2 (by decide +kernel)
private theorem s28 : I [313, 223, 157, 127, 79, 61, 31, 3, 5, 7] 1952 := Impossible.skip 2503 (by decide +kernel) s27
private theorem s29 : I [313, 223, 157, 127, 79, 61, 31, 3, 5, 7] 1951 := Impossible.cases (by decide +kernel) s26 s28
private theorem s30 : I [313, 223, 157, 127, 79, 61, 31, 3, 5, 7] 1784 := Impossible.skip 1951 (by decide +kernel) s29
private theorem s31 : I [313, 223, 157, 127, 79, 61, 31, 3, 5, 7] 1783 := Impossible.cases (by decide +kernel) s24 s30
private theorem s32 : I [313, 223, 157, 127, 79, 61, 31, 3, 5, 7] 975 := Impossible.skip 1783 (by decide +kernel) s31
private theorem s33 : I [313, 223, 157, 127, 79, 61, 31, 3, 5, 7] 488 := Impossible.skip 975 (by decide +kernel) s32
private theorem s34 : I [313, 223, 157, 127, 79, 61, 31, 3, 5, 7] 487 := Impossible.cases (by decide +kernel) s14 s33
private theorem s35 : I [313, 223, 157, 127, 79, 61, 31, 3, 5, 7] 314 := Impossible.skip 487 (by decide +kernel) s34
private theorem s36 : I [1783, 487, 223, 157, 127, 79, 61, 31, 3, 5, 7] 3567 := Impossible.stop 2 (by decide +kernel)
private theorem s37 : I [1783, 487, 223, 157, 127, 79, 61, 31, 3, 5, 7] 1784 := Impossible.skip 3567 (by decide +kernel) s36
private theorem s38 : I [487, 223, 157, 127, 79, 61, 31, 3, 5, 7] 3567 := Impossible.stop 2 (by decide +kernel)
private theorem s39 : I [487, 223, 157, 127, 79, 61, 31, 3, 5, 7] 1784 := Impossible.skip 3567 (by decide +kernel) s38
private theorem s40 : I [487, 223, 157, 127, 79, 61, 31, 3, 5, 7] 1783 := Impossible.cases (by decide +kernel) s37 s39
private theorem s41 : I [487, 223, 157, 127, 79, 61, 31, 3, 5, 7] 975 := Impossible.skip 1783 (by decide +kernel) s40
private theorem s42 : I [487, 223, 157, 127, 79, 61, 31, 3, 5, 7] 488 := Impossible.skip 975 (by decide +kernel) s41
private theorem s43 : I [223, 157, 127, 79, 61, 31, 3, 5, 7] 1783 := Impossible.stop 2 (by decide +kernel)
private theorem s44 : I [223, 157, 127, 79, 61, 31, 3, 5, 7] 975 := Impossible.skip 1783 (by decide +kernel) s43
private theorem s45 : I [223, 157, 127, 79, 61, 31, 3, 5, 7] 488 := Impossible.skip 975 (by decide +kernel) s44
private theorem s46 : I [223, 157, 127, 79, 61, 31, 3, 5, 7] 487 := Impossible.cases (by decide +kernel) s42 s45
private theorem s47 : I [223, 157, 127, 79, 61, 31, 3, 5, 7] 314 := Impossible.skip 487 (by decide +kernel) s46
private theorem s48 : I [223, 157, 127, 79, 61, 31, 3, 5, 7] 313 := Impossible.cases (by decide +kernel) s35 s47
private theorem s49 : I [223, 157, 127, 79, 61, 31, 3, 5, 7] 224 := Impossible.skip 313 (by decide +kernel) s48
private theorem s50 : I [487, 313, 157, 127, 79, 61, 31, 3, 5, 7] 1777 := Impossible.stop 2 (by decide +kernel)
private theorem s51 : I [487, 313, 157, 127, 79, 61, 31, 3, 5, 7] 975 := Impossible.skip 1777 (by decide +kernel) s50
private theorem s52 : I [487, 313, 157, 127, 79, 61, 31, 3, 5, 7] 488 := Impossible.skip 975 (by decide +kernel) s51
private theorem s53 : I [853, 313, 157, 127, 79, 61, 31, 3, 5, 7] 1707 := Impossible.stop 2 (by decide +kernel)
private theorem s54 : I [853, 313, 157, 127, 79, 61, 31, 3, 5, 7] 854 := Impossible.skip 1707 (by decide +kernel) s53
private theorem s55 : I [313, 157, 127, 79, 61, 31, 3, 5, 7] 1707 := Impossible.stop 2 (by decide +kernel)
private theorem s56 : I [313, 157, 127, 79, 61, 31, 3, 5, 7] 854 := Impossible.skip 1707 (by decide +kernel) s55
private theorem s57 : I [313, 157, 127, 79, 61, 31, 3, 5, 7] 853 := Impossible.cases (by decide +kernel) s54 s56
private theorem s58 : I [313, 157, 127, 79, 61, 31, 3, 5, 7] 488 := Impossible.skip 853 (by decide +kernel) s57
private theorem s59 : I [313, 157, 127, 79, 61, 31, 3, 5, 7] 487 := Impossible.cases (by decide +kernel) s52 s58
private theorem s60 : I [313, 157, 127, 79, 61, 31, 3, 5, 7] 314 := Impossible.skip 487 (by decide +kernel) s59
private theorem s61 : I [487, 157, 127, 79, 61, 31, 3, 5, 7] 1777 := Impossible.stop 2 (by decide +kernel)
private theorem s62 : I [487, 157, 127, 79, 61, 31, 3, 5, 7] 975 := Impossible.skip 1777 (by decide +kernel) s61
private theorem s63 : I [487, 157, 127, 79, 61, 31, 3, 5, 7] 488 := Impossible.skip 975 (by decide +kernel) s62
private theorem s64 : I [853, 157, 127, 79, 61, 31, 3, 5, 7] 1707 := Impossible.stop 2 (by decide +kernel)
private theorem s65 : I [853, 157, 127, 79, 61, 31, 3, 5, 7] 854 := Impossible.skip 1707 (by decide +kernel) s64
private theorem s66 : I [157, 127, 79, 61, 31, 3, 5, 7] 1707 := Impossible.stop 2 (by decide +kernel)
private theorem s67 : I [157, 127, 79, 61, 31, 3, 5, 7] 854 := Impossible.skip 1707 (by decide +kernel) s66
private theorem s68 : I [157, 127, 79, 61, 31, 3, 5, 7] 853 := Impossible.cases (by decide +kernel) s65 s67
private theorem s69 : I [157, 127, 79, 61, 31, 3, 5, 7] 488 := Impossible.skip 853 (by decide +kernel) s68
private theorem s70 : I [157, 127, 79, 61, 31, 3, 5, 7] 487 := Impossible.cases (by decide +kernel) s63 s69
private theorem s71 : I [157, 127, 79, 61, 31, 3, 5, 7] 314 := Impossible.skip 487 (by decide +kernel) s70
private theorem s72 : I [157, 127, 79, 61, 31, 3, 5, 7] 313 := Impossible.cases (by decide +kernel) s60 s71
private theorem s73 : I [157, 127, 79, 61, 31, 3, 5, 7] 224 := Impossible.skip 313 (by decide +kernel) s72
private theorem s74 : I [157, 127, 79, 61, 31, 3, 5, 7] 223 := Impossible.cases (by decide +kernel) s49 s73
private theorem s75 : I [157, 127, 79, 61, 31, 3, 5, 7] 158 := Impossible.skip 223 (by decide +kernel) s74
private theorem s76 : I [631, 487, 223, 127, 79, 61, 31, 3, 5, 7] 1263 := Impossible.stop 2 (by decide +kernel)
private theorem s77 : I [631, 487, 223, 127, 79, 61, 31, 3, 5, 7] 632 := Impossible.skip 1263 (by decide +kernel) s76
private theorem s78 : I [487, 223, 127, 79, 61, 31, 3, 5, 7] 1263 := Impossible.stop 2 (by decide +kernel)
private theorem s79 : I [487, 223, 127, 79, 61, 31, 3, 5, 7] 632 := Impossible.skip 1263 (by decide +kernel) s78
private theorem s80 : I [487, 223, 127, 79, 61, 31, 3, 5, 7] 631 := Impossible.cases (by decide +kernel) s77 s79
private theorem s81 : I [487, 223, 127, 79, 61, 31, 3, 5, 7] 488 := Impossible.skip 631 (by decide +kernel) s80
private theorem s82 : I [631, 223, 127, 79, 61, 31, 3, 5, 7] 1263 := Impossible.stop 2 (by decide +kernel)
private theorem s83 : I [631, 223, 127, 79, 61, 31, 3, 5, 7] 632 := Impossible.skip 1263 (by decide +kernel) s82
private theorem s84 : I [223, 127, 79, 61, 31, 3, 5, 7] 1263 := Impossible.stop 2 (by decide +kernel)
private theorem s85 : I [223, 127, 79, 61, 31, 3, 5, 7] 632 := Impossible.skip 1263 (by decide +kernel) s84
private theorem s86 : I [223, 127, 79, 61, 31, 3, 5, 7] 631 := Impossible.cases (by decide +kernel) s83 s85
private theorem s87 : I [223, 127, 79, 61, 31, 3, 5, 7] 488 := Impossible.skip 631 (by decide +kernel) s86
private theorem s88 : I [223, 127, 79, 61, 31, 3, 5, 7] 487 := Impossible.cases (by decide +kernel) s81 s87
private theorem s89 : I [223, 127, 79, 61, 31, 3, 5, 7] 447 := Impossible.skip 487 (by decide +kernel) s88
private theorem s90 : I [223, 127, 79, 61, 31, 3, 5, 7] 224 := Impossible.skip 447 (by decide +kernel) s89
private theorem s91 : I [631, 487, 127, 79, 61, 31, 3, 5, 7] 1263 := Impossible.stop 2 (by decide +kernel)
private theorem s92 : I [631, 487, 127, 79, 61, 31, 3, 5, 7] 632 := Impossible.skip 1263 (by decide +kernel) s91
private theorem s93 : I [487, 127, 79, 61, 31, 3, 5, 7] 1263 := Impossible.stop 2 (by decide +kernel)
private theorem s94 : I [487, 127, 79, 61, 31, 3, 5, 7] 632 := Impossible.skip 1263 (by decide +kernel) s93
private theorem s95 : I [487, 127, 79, 61, 31, 3, 5, 7] 631 := Impossible.cases (by decide +kernel) s92 s94
private theorem s96 : I [487, 127, 79, 61, 31, 3, 5, 7] 488 := Impossible.skip 631 (by decide +kernel) s95
private theorem s97 : I [631, 127, 79, 61, 31, 3, 5, 7] 853 := Impossible.stop 2 (by decide +kernel)
private theorem s98 : I [631, 127, 79, 61, 31, 3, 5, 7] 632 := Impossible.skip 853 (by decide +kernel) s97
private theorem s99 : I [127, 79, 61, 31, 3, 5, 7] 853 := Impossible.stop 2 (by decide +kernel)
private theorem s100 : I [127, 79, 61, 31, 3, 5, 7] 632 := Impossible.skip 853 (by decide +kernel) s99
private theorem s101 : I [127, 79, 61, 31, 3, 5, 7] 631 := Impossible.cases (by decide +kernel) s98 s100
private theorem s102 : I [127, 79, 61, 31, 3, 5, 7] 488 := Impossible.skip 631 (by decide +kernel) s101
private theorem s103 : I [127, 79, 61, 31, 3, 5, 7] 487 := Impossible.cases (by decide +kernel) s96 s102
private theorem s104 : I [127, 79, 61, 31, 3, 5, 7] 447 := Impossible.skip 487 (by decide +kernel) s103
private theorem s105 : I [127, 79, 61, 31, 3, 5, 7] 224 := Impossible.skip 447 (by decide +kernel) s104
private theorem s106 : I [127, 79, 61, 31, 3, 5, 7] 223 := Impossible.cases (by decide +kernel) s90 s105
private theorem s107 : I [127, 79, 61, 31, 3, 5, 7] 158 := Impossible.skip 223 (by decide +kernel) s106
private theorem s108 : I [127, 79, 61, 31, 3, 5, 7] 157 := Impossible.cases (by decide +kernel) s75 s107
private theorem s109 : I [127, 79, 61, 31, 3, 5, 7] 128 := Impossible.skip 157 (by decide +kernel) s108
private theorem s110 : I [487, 313, 223, 157, 79, 61, 31, 3, 5, 7] 1783 := Impossible.stop 2 (by decide +kernel)
private theorem s111 : I [487, 313, 223, 157, 79, 61, 31, 3, 5, 7] 975 := Impossible.skip 1783 (by decide +kernel) s110
private theorem s112 : I [487, 313, 223, 157, 79, 61, 31, 3, 5, 7] 488 := Impossible.skip 975 (by decide +kernel) s111
private theorem s113 : I [313, 223, 157, 79, 61, 31, 3, 5, 7] 975 := Impossible.stop 2 (by decide +kernel)
private theorem s114 : I [313, 223, 157, 79, 61, 31, 3, 5, 7] 488 := Impossible.skip 975 (by decide +kernel) s113
private theorem s115 : I [313, 223, 157, 79, 61, 31, 3, 5, 7] 487 := Impossible.cases (by decide +kernel) s112 s114
private theorem s116 : I [313, 223, 157, 79, 61, 31, 3, 5, 7] 314 := Impossible.skip 487 (by decide +kernel) s115
private theorem s117 : I [487, 223, 157, 79, 61, 31, 3, 5, 7] 975 := Impossible.stop 2 (by decide +kernel)
private theorem s118 : I [487, 223, 157, 79, 61, 31, 3, 5, 7] 488 := Impossible.skip 975 (by decide +kernel) s117
private theorem s119 : I [223, 157, 79, 61, 31, 3, 5, 7] 975 := Impossible.stop 2 (by decide +kernel)
private theorem s120 : I [223, 157, 79, 61, 31, 3, 5, 7] 488 := Impossible.skip 975 (by decide +kernel) s119
private theorem s121 : I [223, 157, 79, 61, 31, 3, 5, 7] 487 := Impossible.cases (by decide +kernel) s118 s120
private theorem s122 : I [223, 157, 79, 61, 31, 3, 5, 7] 314 := Impossible.skip 487 (by decide +kernel) s121
private theorem s123 : I [223, 157, 79, 61, 31, 3, 5, 7] 313 := Impossible.cases (by decide +kernel) s116 s122
private theorem s124 : I [223, 157, 79, 61, 31, 3, 5, 7] 224 := Impossible.skip 313 (by decide +kernel) s123
private theorem s125 : I [487, 313, 157, 79, 61, 31, 3, 5, 7] 975 := Impossible.stop 2 (by decide +kernel)
private theorem s126 : I [487, 313, 157, 79, 61, 31, 3, 5, 7] 488 := Impossible.skip 975 (by decide +kernel) s125
private theorem s127 : I [313, 157, 79, 61, 31, 3, 5, 7] 853 := Impossible.stop 2 (by decide +kernel)
private theorem s128 : I [313, 157, 79, 61, 31, 3, 5, 7] 488 := Impossible.skip 853 (by decide +kernel) s127
private theorem s129 : I [313, 157, 79, 61, 31, 3, 5, 7] 487 := Impossible.cases (by decide +kernel) s126 s128
private theorem s130 : I [313, 157, 79, 61, 31, 3, 5, 7] 314 := Impossible.skip 487 (by decide +kernel) s129
private theorem s131 : I [487, 157, 79, 61, 31, 3, 5, 7] 975 := Impossible.stop 2 (by decide +kernel)
private theorem s132 : I [487, 157, 79, 61, 31, 3, 5, 7] 488 := Impossible.skip 975 (by decide +kernel) s131
private theorem s133 : I [157, 79, 61, 31, 3, 5, 7] 853 := Impossible.stop 2 (by decide +kernel)
private theorem s134 : I [157, 79, 61, 31, 3, 5, 7] 488 := Impossible.skip 853 (by decide +kernel) s133
private theorem s135 : I [157, 79, 61, 31, 3, 5, 7] 487 := Impossible.cases (by decide +kernel) s132 s134
private theorem s136 : I [157, 79, 61, 31, 3, 5, 7] 314 := Impossible.skip 487 (by decide +kernel) s135
private theorem s137 : I [157, 79, 61, 31, 3, 5, 7] 313 := Impossible.cases (by decide +kernel) s130 s136
private theorem s138 : I [157, 79, 61, 31, 3, 5, 7] 224 := Impossible.skip 313 (by decide +kernel) s137
private theorem s139 : I [157, 79, 61, 31, 3, 5, 7] 223 := Impossible.cases (by decide +kernel) s124 s138
private theorem s140 : I [157, 79, 61, 31, 3, 5, 7] 158 := Impossible.skip 223 (by decide +kernel) s139
private theorem s141 : I [487, 223, 79, 61, 31, 3, 5, 7] 631 := Impossible.stop 2 (by decide +kernel)
private theorem s142 : I [487, 223, 79, 61, 31, 3, 5, 7] 488 := Impossible.skip 631 (by decide +kernel) s141
private theorem s143 : I [223, 79, 61, 31, 3, 5, 7] 631 := Impossible.stop 2 (by decide +kernel)
private theorem s144 : I [223, 79, 61, 31, 3, 5, 7] 488 := Impossible.skip 631 (by decide +kernel) s143
private theorem s145 : I [223, 79, 61, 31, 3, 5, 7] 487 := Impossible.cases (by decide +kernel) s142 s144
private theorem s146 : I [223, 79, 61, 31, 3, 5, 7] 447 := Impossible.skip 487 (by decide +kernel) s145
private theorem s147 : I [223, 79, 61, 31, 3, 5, 7] 224 := Impossible.skip 447 (by decide +kernel) s146
private theorem s148 : I [79, 61, 31, 3, 5, 7] 487 := Impossible.stop 2 (by decide +kernel)
private theorem s149 : I [79, 61, 31, 3, 5, 7] 447 := Impossible.skip 487 (by decide +kernel) s148
private theorem s150 : I [79, 61, 31, 3, 5, 7] 224 := Impossible.skip 447 (by decide +kernel) s149
private theorem s151 : I [79, 61, 31, 3, 5, 7] 223 := Impossible.cases (by decide +kernel) s147 s150
private theorem s152 : I [79, 61, 31, 3, 5, 7] 158 := Impossible.skip 223 (by decide +kernel) s151
private theorem s153 : I [79, 61, 31, 3, 5, 7] 157 := Impossible.cases (by decide +kernel) s140 s152
private theorem s154 : I [79, 61, 31, 3, 5, 7] 128 := Impossible.skip 157 (by decide +kernel) s153
private theorem s155 : I [79, 61, 31, 3, 5, 7] 127 := Impossible.cases (by decide +kernel) s109 s154
private theorem s156 : I [79, 61, 31, 3, 5, 7] 80 := Impossible.skip 127 (by decide +kernel) s155
private theorem s157 : I [487, 277, 139, 127, 61, 31, 3, 5, 7] 975 := Impossible.stop 2 (by decide +kernel)
private theorem s158 : I [487, 277, 139, 127, 61, 31, 3, 5, 7] 488 := Impossible.skip 975 (by decide +kernel) s157
private theorem s159 : I [277, 139, 127, 61, 31, 3, 5, 7] 975 := Impossible.stop 1 (by decide +kernel)
private theorem s160 : I [277, 139, 127, 61, 31, 3, 5, 7] 488 := Impossible.skip 975 (by decide +kernel) s159
private theorem s161 : I [277, 139, 127, 61, 31, 3, 5, 7] 487 := Impossible.cases (by decide +kernel) s158 s160
private theorem s162 : I [277, 139, 127, 61, 31, 3, 5, 7] 278 := Impossible.skip 487 (by decide +kernel) s161
private theorem s163 : I [487, 139, 127, 61, 31, 3, 5, 7] 975 := Impossible.stop 1 (by decide +kernel)
private theorem s164 : I [487, 139, 127, 61, 31, 3, 5, 7] 488 := Impossible.skip 975 (by decide +kernel) s163
private theorem s165 : I [139, 127, 61, 31, 3, 5, 7] 975 := Impossible.stop 1 (by decide +kernel)
private theorem s166 : I [139, 127, 61, 31, 3, 5, 7] 488 := Impossible.skip 975 (by decide +kernel) s165
private theorem s167 : I [139, 127, 61, 31, 3, 5, 7] 487 := Impossible.cases (by decide +kernel) s164 s166
private theorem s168 : I [139, 127, 61, 31, 3, 5, 7] 278 := Impossible.skip 487 (by decide +kernel) s167
private theorem s169 : I [139, 127, 61, 31, 3, 5, 7] 277 := Impossible.cases (by decide +kernel) s162 s168
private theorem s170 : I [139, 127, 61, 31, 3, 5, 7] 140 := Impossible.skip 277 (by decide +kernel) s169
private theorem s171 : I [487, 223, 127, 61, 31, 3, 5, 7] 975 := Impossible.stop 1 (by decide +kernel)
private theorem s172 : I [487, 223, 127, 61, 31, 3, 5, 7] 488 := Impossible.skip 975 (by decide +kernel) s171
private theorem s173 : I [223, 127, 61, 31, 3, 5, 7] 975 := Impossible.stop 1 (by decide +kernel)
private theorem s174 : I [223, 127, 61, 31, 3, 5, 7] 488 := Impossible.skip 975 (by decide +kernel) s173
private theorem s175 : I [223, 127, 61, 31, 3, 5, 7] 487 := Impossible.cases (by decide +kernel) s172 s174
private theorem s176 : I [223, 127, 61, 31, 3, 5, 7] 447 := Impossible.skip 487 (by decide +kernel) s175
private theorem s177 : I [223, 127, 61, 31, 3, 5, 7] 224 := Impossible.skip 447 (by decide +kernel) s176
private theorem s178 : I [127, 61, 31, 3, 5, 7] 487 := Impossible.stop 2 (by decide +kernel)
private theorem s179 : I [127, 61, 31, 3, 5, 7] 447 := Impossible.skip 487 (by decide +kernel) s178
private theorem s180 : I [127, 61, 31, 3, 5, 7] 224 := Impossible.skip 447 (by decide +kernel) s179
private theorem s181 : I [127, 61, 31, 3, 5, 7] 223 := Impossible.cases (by decide +kernel) s177 s180
private theorem s182 : I [127, 61, 31, 3, 5, 7] 140 := Impossible.skip 223 (by decide +kernel) s181
private theorem s183 : I [127, 61, 31, 3, 5, 7] 139 := Impossible.cases (by decide +kernel) s170 s182
private theorem s184 : I [127, 61, 31, 3, 5, 7] 128 := Impossible.skip 139 (by decide +kernel) s183
private theorem s185 : I [277, 139, 61, 31, 3, 5, 7] 487 := Impossible.stop 1 (by decide +kernel)
private theorem s186 : I [277, 139, 61, 31, 3, 5, 7] 278 := Impossible.skip 487 (by decide +kernel) s185
private theorem s187 : I [139, 61, 31, 3, 5, 7] 487 := Impossible.stop 1 (by decide +kernel)
private theorem s188 : I [139, 61, 31, 3, 5, 7] 278 := Impossible.skip 487 (by decide +kernel) s187
private theorem s189 : I [139, 61, 31, 3, 5, 7] 277 := Impossible.cases (by decide +kernel) s186 s188
private theorem s190 : I [139, 61, 31, 3, 5, 7] 140 := Impossible.skip 277 (by decide +kernel) s189
private theorem s191 : I [223, 61, 31, 3, 5, 7] 447 := Impossible.stop 1 (by decide +kernel)
private theorem s192 : I [223, 61, 31, 3, 5, 7] 224 := Impossible.skip 447 (by decide +kernel) s191
private theorem s193 : I [61, 31, 3, 5, 7] 447 := Impossible.stop 1 (by decide +kernel)
private theorem s194 : I [61, 31, 3, 5, 7] 224 := Impossible.skip 447 (by decide +kernel) s193
private theorem s195 : I [61, 31, 3, 5, 7] 223 := Impossible.cases (by decide +kernel) s192 s194
private theorem s196 : I [61, 31, 3, 5, 7] 140 := Impossible.skip 223 (by decide +kernel) s195
private theorem s197 : I [61, 31, 3, 5, 7] 139 := Impossible.cases (by decide +kernel) s190 s196
private theorem s198 : I [61, 31, 3, 5, 7] 128 := Impossible.skip 139 (by decide +kernel) s197
private theorem s199 : I [61, 31, 3, 5, 7] 127 := Impossible.cases (by decide +kernel) s184 s198
private theorem s200 : I [61, 31, 3, 5, 7] 80 := Impossible.skip 127 (by decide +kernel) s199
private theorem s201 : I [61, 31, 3, 5, 7] 79 := Impossible.cases (by decide +kernel) s156 s200
private theorem s202 : I [61, 31, 3, 5, 7] 62 := Impossible.skip 79 (by decide +kernel) s201
private theorem s203 : I [313, 223, 157, 127, 79, 31, 3, 5, 7] 991 := Impossible.stop 2 (by decide +kernel)
private theorem s204 : I [313, 223, 157, 127, 79, 31, 3, 5, 7] 627 := Impossible.skip 991 (by decide +kernel) s203
private theorem s205 : I [313, 223, 157, 127, 79, 31, 3, 5, 7] 314 := Impossible.skip 627 (by decide +kernel) s204
private theorem s206 : I [223, 157, 127, 79, 31, 3, 5, 7] 627 := Impossible.stop 2 (by decide +kernel)
private theorem s207 : I [223, 157, 127, 79, 31, 3, 5, 7] 314 := Impossible.skip 627 (by decide +kernel) s206
private theorem s208 : I [223, 157, 127, 79, 31, 3, 5, 7] 313 := Impossible.cases (by decide +kernel) s205 s207
private theorem s209 : I [223, 157, 127, 79, 31, 3, 5, 7] 224 := Impossible.skip 313 (by decide +kernel) s208
private theorem s210 : I [433, 313, 157, 127, 79, 31, 3, 5, 7] 867 := Impossible.stop 1 (by decide +kernel)
private theorem s211 : I [433, 313, 157, 127, 79, 31, 3, 5, 7] 434 := Impossible.skip 867 (by decide +kernel) s210
private theorem s212 : I [313, 157, 127, 79, 31, 3, 5, 7] 867 := Impossible.stop 1 (by decide +kernel)
private theorem s213 : I [313, 157, 127, 79, 31, 3, 5, 7] 434 := Impossible.skip 867 (by decide +kernel) s212
private theorem s214 : I [313, 157, 127, 79, 31, 3, 5, 7] 433 := Impossible.cases (by decide +kernel) s211 s213
private theorem s215 : I [313, 157, 127, 79, 31, 3, 5, 7] 314 := Impossible.skip 433 (by decide +kernel) s214
private theorem s216 : I [433, 157, 127, 79, 31, 3, 5, 7] 867 := Impossible.stop 1 (by decide +kernel)
private theorem s217 : I [433, 157, 127, 79, 31, 3, 5, 7] 434 := Impossible.skip 867 (by decide +kernel) s216
private theorem s218 : I [157, 127, 79, 31, 3, 5, 7] 867 := Impossible.stop 1 (by decide +kernel)
private theorem s219 : I [157, 127, 79, 31, 3, 5, 7] 434 := Impossible.skip 867 (by decide +kernel) s218
private theorem s220 : I [157, 127, 79, 31, 3, 5, 7] 433 := Impossible.cases (by decide +kernel) s217 s219
private theorem s221 : I [157, 127, 79, 31, 3, 5, 7] 314 := Impossible.skip 433 (by decide +kernel) s220
private theorem s222 : I [157, 127, 79, 31, 3, 5, 7] 313 := Impossible.cases (by decide +kernel) s215 s221
private theorem s223 : I [157, 127, 79, 31, 3, 5, 7] 224 := Impossible.skip 313 (by decide +kernel) s222
private theorem s224 : I [157, 127, 79, 31, 3, 5, 7] 223 := Impossible.cases (by decide +kernel) s209 s223
private theorem s225 : I [157, 127, 79, 31, 3, 5, 7] 158 := Impossible.skip 223 (by decide +kernel) s224
private theorem s226 : I [223, 127, 79, 31, 3, 5, 7] 631 := Impossible.stop 1 (by decide +kernel)
private theorem s227 : I [223, 127, 79, 31, 3, 5, 7] 447 := Impossible.skip 631 (by decide +kernel) s226
private theorem s228 : I [223, 127, 79, 31, 3, 5, 7] 224 := Impossible.skip 447 (by decide +kernel) s227
private theorem s229 : I [127, 79, 31, 3, 5, 7] 433 := Impossible.stop 2 (by decide +kernel)
private theorem s230 : I [127, 79, 31, 3, 5, 7] 224 := Impossible.skip 433 (by decide +kernel) s229
private theorem s231 : I [127, 79, 31, 3, 5, 7] 223 := Impossible.cases (by decide +kernel) s228 s230
private theorem s232 : I [127, 79, 31, 3, 5, 7] 158 := Impossible.skip 223 (by decide +kernel) s231
private theorem s233 : I [127, 79, 31, 3, 5, 7] 157 := Impossible.cases (by decide +kernel) s225 s232
private theorem s234 : I [127, 79, 31, 3, 5, 7] 128 := Impossible.skip 157 (by decide +kernel) s233
private theorem s235 : I [313, 223, 157, 79, 31, 3, 5, 7] 627 := Impossible.stop 1 (by decide +kernel)
private theorem s236 : I [313, 223, 157, 79, 31, 3, 5, 7] 314 := Impossible.skip 627 (by decide +kernel) s235
private theorem s237 : I [223, 157, 79, 31, 3, 5, 7] 627 := Impossible.stop 1 (by decide +kernel)
private theorem s238 : I [223, 157, 79, 31, 3, 5, 7] 314 := Impossible.skip 627 (by decide +kernel) s237
private theorem s239 : I [223, 157, 79, 31, 3, 5, 7] 313 := Impossible.cases (by decide +kernel) s236 s238
private theorem s240 : I [223, 157, 79, 31, 3, 5, 7] 224 := Impossible.skip 313 (by decide +kernel) s239
private theorem s241 : I [313, 157, 79, 31, 3, 5, 7] 433 := Impossible.stop 1 (by decide +kernel)
private theorem s242 : I [313, 157, 79, 31, 3, 5, 7] 314 := Impossible.skip 433 (by decide +kernel) s241
private theorem s243 : I [157, 79, 31, 3, 5, 7] 433 := Impossible.stop 1 (by decide +kernel)
private theorem s244 : I [157, 79, 31, 3, 5, 7] 314 := Impossible.skip 433 (by decide +kernel) s243
private theorem s245 : I [157, 79, 31, 3, 5, 7] 313 := Impossible.cases (by decide +kernel) s242 s244
private theorem s246 : I [157, 79, 31, 3, 5, 7] 224 := Impossible.skip 313 (by decide +kernel) s245
private theorem s247 : I [157, 79, 31, 3, 5, 7] 223 := Impossible.cases (by decide +kernel) s240 s246
private theorem s248 : I [157, 79, 31, 3, 5, 7] 158 := Impossible.skip 223 (by decide +kernel) s247
private theorem s249 : I [223, 79, 31, 3, 5, 7] 447 := Impossible.stop 1 (by decide +kernel)
private theorem s250 : I [223, 79, 31, 3, 5, 7] 224 := Impossible.skip 447 (by decide +kernel) s249
private theorem s251 : I [79, 31, 3, 5, 7] 433 := Impossible.stop 1 (by decide +kernel)
private theorem s252 : I [79, 31, 3, 5, 7] 224 := Impossible.skip 433 (by decide +kernel) s251
private theorem s253 : I [79, 31, 3, 5, 7] 223 := Impossible.cases (by decide +kernel) s250 s252
private theorem s254 : I [79, 31, 3, 5, 7] 158 := Impossible.skip 223 (by decide +kernel) s253
private theorem s255 : I [79, 31, 3, 5, 7] 157 := Impossible.cases (by decide +kernel) s248 s254
private theorem s256 : I [79, 31, 3, 5, 7] 128 := Impossible.skip 157 (by decide +kernel) s255
private theorem s257 : I [79, 31, 3, 5, 7] 127 := Impossible.cases (by decide +kernel) s234 s256
private theorem s258 : I [79, 31, 3, 5, 7] 80 := Impossible.skip 127 (by decide +kernel) s257
private theorem s259 : I [277, 139, 127, 31, 3, 5, 7] 555 := Impossible.stop 1 (by decide +kernel)
private theorem s260 : I [277, 139, 127, 31, 3, 5, 7] 278 := Impossible.skip 555 (by decide +kernel) s259
private theorem s261 : I [139, 127, 31, 3, 5, 7] 555 := Impossible.stop 1 (by decide +kernel)
private theorem s262 : I [139, 127, 31, 3, 5, 7] 278 := Impossible.skip 555 (by decide +kernel) s261
private theorem s263 : I [139, 127, 31, 3, 5, 7] 277 := Impossible.cases (by decide +kernel) s260 s262
private theorem s264 : I [139, 127, 31, 3, 5, 7] 140 := Impossible.skip 277 (by decide +kernel) s263
private theorem s265 : I [223, 127, 31, 3, 5, 7] 447 := Impossible.stop 1 (by decide +kernel)
private theorem s266 : I [223, 127, 31, 3, 5, 7] 224 := Impossible.skip 447 (by decide +kernel) s265
private theorem s267 : I [127, 31, 3, 5, 7] 433 := Impossible.stop 1 (by decide +kernel)
private theorem s268 : I [127, 31, 3, 5, 7] 224 := Impossible.skip 433 (by decide +kernel) s267
private theorem s269 : I [127, 31, 3, 5, 7] 223 := Impossible.cases (by decide +kernel) s266 s268
private theorem s270 : I [127, 31, 3, 5, 7] 140 := Impossible.skip 223 (by decide +kernel) s269
private theorem s271 : I [127, 31, 3, 5, 7] 139 := Impossible.cases (by decide +kernel) s264 s270
private theorem s272 : I [127, 31, 3, 5, 7] 128 := Impossible.skip 139 (by decide +kernel) s271
private theorem s273 : I [139, 31, 3, 5, 7] 277 := Impossible.stop 1 (by decide +kernel)
private theorem s274 : I [139, 31, 3, 5, 7] 140 := Impossible.skip 277 (by decide +kernel) s273
private theorem s275 : I [31, 3, 5, 7] 223 := Impossible.stop 1 (by decide +kernel)
private theorem s276 : I [31, 3, 5, 7] 140 := Impossible.skip 223 (by decide +kernel) s275
private theorem s277 : I [31, 3, 5, 7] 139 := Impossible.cases (by decide +kernel) s274 s276
private theorem s278 : I [31, 3, 5, 7] 128 := Impossible.skip 139 (by decide +kernel) s277
private theorem s279 : I [31, 3, 5, 7] 127 := Impossible.cases (by decide +kernel) s272 s278
private theorem s280 : I [31, 3, 5, 7] 80 := Impossible.skip 127 (by decide +kernel) s279
private theorem s281 : I [31, 3, 5, 7] 79 := Impossible.cases (by decide +kernel) s258 s280
private theorem s282 : I [31, 3, 5, 7] 62 := Impossible.skip 79 (by decide +kernel) s281
private theorem s283 : I [31, 3, 5, 7] 61 := Impossible.cases (by decide +kernel) s202 s282
private theorem s284 : I [31, 3, 5, 7] 32 := Impossible.skip 61 (by decide +kernel) s283
private theorem s285 : I [79, 3, 5, 7] 127 := Impossible.stop 1 (by decide +kernel)
private theorem s286 : I [79, 3, 5, 7] 80 := Impossible.skip 127 (by decide +kernel) s285
private theorem s287 : I [3, 5, 7] 127 := Impossible.stop 1 (by decide +kernel)
private theorem s288 : I [3, 5, 7] 80 := Impossible.skip 127 (by decide +kernel) s287
private theorem s289 : I [3, 5, 7] 79 := Impossible.cases (by decide +kernel) s286 s288
private theorem s290 : I [3, 5, 7] 63 := Impossible.skip 79 (by decide +kernel) s289
private theorem s291 : I [3, 5, 7] 32 := Impossible.skip 63 (by decide +kernel) s290
private theorem s292 : I [3, 5, 7] 31 := Impossible.cases (by decide +kernel) s284 s291
private theorem s293 : I [3, 5, 7] 20 := Impossible.skip 31 (by decide +kernel) s292
end
end
theorem ruled : I [3, 5, 7] 20 := s293
end OMA.UnitaryForest.none

open OMA.UnitaryForest

set_option maxRecDepth 16384 in
theorem OMAParent.parentSolution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R3.H3 := by
  refine ⟨0, ?_⟩
  intro n hn hs _ _ hm h3 h5 h7 h13n h19n _ _
  exfalso
  let P := simple n 257
  have memP {p : ℕ} (hp : p.Prime) (hp2 : p≠2) (hz : p≠257) : p∈P ↔ p∣n := by
    simp only [P,simple,Finset.mem_filter,Finset.mem_erase,Finset.mem_singleton]
    exact ⟨fun h => Nat.dvd_of_mem_primeFactors h.1.2,fun h => ⟨⟨hp2,Nat.mem_primeFactors.mpr
      ⟨hp,h,hn.2.ne'⟩⟩,hz⟩⟩
  obtain ⟨C,lo,hi⟩ := prepare hn hs hm
  have h3p := (memP (by decide : Nat.Prime 3) (by decide) (by decide)).2 h3
  have h5p := (memP (by decide : Nat.Prime 5) (by decide) (by decide)).2 h5
  have h7p := (memP (by decide : Nat.Prime 7) (by decide) (by decide)).2 h7
  have had := allowed C h5p
  have small (p : ℕ) (hp : p∈P) (hlt : p<32) : p ∈ [3,5,7,13,19,31] := by
    have htab : ∀ p : Fin 32, (p:ℕ).Prime → p.val≠2 →
        (decide (p.val≤5) || decide (p.val%3=1))=true → p.val∈[3,5,7,13,19,31] := by decide +kernel
    exact htab ⟨p,hlt⟩ (C.primes _ hp).1 (C.primes _ hp).2 (had p hp)
  have h13 : 13∉P := fun h => h13n ((memP (by decide) (by decide) (by decide)).1 h)
  have h : 19∉P := fun h => h19n ((memP (by decide) (by decide) (by decide)).1 h)
  apply none.ruled P C (by norm_num) lo hi had
  refine ⟨by simpa only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq] using
    (show 3∈P ∧ 5∈P ∧ 7∈P from ⟨h3p,h5p,h7p⟩),by decide,?_⟩
  intro p hp hlt
  have hc := small p hp (by omega)
  have h1 : p≠13 := fun e => h13 (e ▸ hp)
  have h2 : p≠19 := fun e => h (e ▸ hp)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc ⊢
  omega

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R3_H3_R1.H1 := by
  unfold OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R3_H3_R1.H1
  obtain ⟨A, hA⟩ := OMAParent.parentSolution
  refine ⟨A, fun n => ?_⟩
  intro hU hsq h257 h16 h24 h3 h5 h7 h13 h19 h31 hd
  exact hA n hU hsq h257 h16 h24 h3 h5 h7 h13 h19 h31 (Or.inl hd)
