import OMAReductions.R_oeis_a362631_R1

/-!
The conjecture on A362631 asks for every positive integer. We first prove,
for each odd prime p that the sequence contains the whole column
p, 2p, ..., p(p+1). A counting argument prevents the first product of p
and a larger prime from arriving while one of these entries is missing.

The observation that a gap after a multiple of the largest prime forces
another multiple is also used in the sibling prime-order proof.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/oeis-a362631.R1.H2.lean#L182-L189 (via LTS Wiki)
-/

-- Adapted from @JohnnyHBomb's reduction for A362631 on PR #261973.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/837055d8e83bbcb61f0967ffdab3e9c39956aae1/reductions/oeis-a362631.R1.H1.R1.lean

namespace OMA.R_oeis_a362631_R1_H1_R3

open OMA.S_oeis_a362631

lemma young (i : ℕ) (hi : i ≤ 3) : a i = i := by simp [a, hi]

lemma head_step (k : ℕ) : a (k+4) = next (terms k) := by
  simp [a, show ¬ k+4 ≤ 3 by omega, show k+4-3 = k+1 by omega, terms]

lemma history (k : ℕ) :
    (∃ l, terms k = a (k+3) :: a (k+2) :: l) ∧
    ∀ v, v ∈ terms k ↔ ∃ i, 0 < i ∧ i ≤ k+3 ∧ a i = v := by
  induction k with
  | zero =>
    constructor
    · exact ⟨[1], by rw [young 3 le_rfl, young 2 (by decide)]; rfl⟩
    · intro v
      constructor
      · simp only [terms, List.mem_cons, List.not_mem_nil, or_false]
        rintro (rfl | rfl | rfl)
        · exact ⟨3, by decide, by decide, young 3 le_rfl⟩
        · exact ⟨2, by decide, by decide, young 2 (by decide)⟩
        · exact ⟨1, by decide, by decide, young 1 (by decide)⟩
      · rintro ⟨i, hi, hi', rfl⟩
        rw [young i hi']
        simp [terms]
        omega
  | succ k ih =>
    have recEq : terms (k+1) = a (k+4) :: terms k := by rw [head_step]; rfl
    constructor
    · obtain ⟨l, hl⟩ := ih.1
      exact ⟨a (k+2) :: l, by rw [recEq, hl]⟩
    · intro v
      rw [recEq, List.mem_cons, ih.2]
      constructor
      · rintro (rfl | ⟨i,h,t,hv⟩)
        · exact ⟨k+4, by omega, le_rfl, rfl⟩
        · exact ⟨i,h,by omega,hv⟩
      · rintro ⟨i,h,t,rfl⟩
        by_cases hi : i = k+4
        · exact Or.inl (by rw [hi])
        · exact Or.inr ⟨i,h,by omega,rfl⟩

/-- An indexed specification of a greedy turn, including the fallback d = 1. -/
lemma rule (i : ℕ) (hi : 4 ≤ i) :
    0 < a i ∧ (∀ j, 0 < j → j < i → a j ≠ a i) ∧
    ∃ d : ℕ, 0 < d ∧ (d = 1 ∨ d.Prime ∧ d ∣ a (i-2) ∧ ¬ d ∣ a (i-1)) ∧
      (∀ p : ℕ, p.Prime → a (i-2) ≠ 0 → p ∣ a (i-2) → (¬ p ∣ a (i-1)) → p ≤ d) ∧
      d ∣ a i ∧ ∀ v : ℕ, 0 < v → d ∣ v → v < a i → ∃ j, 0 < j ∧ j < i ∧ a j = v := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' hi
  obtain ⟨⟨l, hl⟩, mem⟩ := history k
  let S := (a (k+2)).primeFactors.filter (fun p => ¬ p ∣ a (k+3))
  let d := if h : S.Nonempty then S.max' h else 1
  have hspec : d = 1 ∨ d.Prime ∧ d ∣ a (k+2) ∧ ¬ d ∣ a (k+3) := by
    by_cases h : S.Nonempty
    · have hmem : d ∈ S := by simp only [d, dif_pos h]; exact Finset.max'_mem _ h
      obtain ⟨hfac, hh⟩ := Finset.mem_filter.mp hmem
      exact Or.inr ⟨(Nat.mem_primeFactors.mp hfac).1, (Nat.mem_primeFactors.mp hfac).2.1, hh⟩
    · exact Or.inl (by simp [d,h])
  have hd : 0 < d := hspec.elim (fun e => by omega) (fun r => r.1.pos)
  let U := {v : ℕ | 0 < v ∧ v ∉ terms k ∧ d ∣ v}
  have he : a (k+4) = sInf U := by
    rw [head_step]
    unfold U
    rw [hl]
    by_cases h : (a (k+2)).primeFactors.filter (fun p => ¬ p ∣ a (k+3)) |>.Nonempty <;>
      simp [next,d,S,h]
  have hne : U.Nonempty := by
    let w := (terms k).toFinset.sup id
    have hw : w < d * (w+1) := lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_mul_of_pos_left _ hd)
    refine ⟨d*(w+1), by omega, ?_, dvd_mul_right _ _⟩
    intro hm
    exact hw.not_ge (Finset.le_sup (f := id) (List.mem_toFinset.mpr hm))
  have ok : a (k+4) ∈ U := he.symm ▸ Nat.sInf_mem hne
  obtain ⟨hpos, hnew, hdiv⟩ := ok
  refine ⟨hpos, fun j hj hj' hjv => hnew ((mem _).mpr ⟨j,hj,by omega,hjv⟩),
    d,hd,hspec,?_,hdiv,?_⟩
  · intro p hp hz hy hx
    have hm : p ∈ S := Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp,hy,hz⟩,hx⟩
    have hs : S.Nonempty := ⟨p,hm⟩
    rw [show d = S.max' hs by simp [d, hs]]
    exact Finset.le_max' _ _ hm
  · intro v hv hvd hlt
    have hv' : v ∈ terms k := by
      by_contra h
      have hc : a (k+4) ≤ v := he.trans_le (Nat.sInf_le (s := U) ⟨hv,h,hvd⟩)
      omega
    obtain ⟨j,hj,hj',hjv⟩ := (mem v).mp hv'
    exact ⟨j,hj,by omega,hjv⟩

lemma positive {j : ℕ} (hj : 0 < j) : 0 < a j := by
  by_cases h : j ≤ 3
  · rwa [young j h]
  · exact (rule j (by omega)).1

lemma distinct {i j : ℕ} (hi : 0 < i) (hj : 0 < j) (he : a i = a j) : i = j := by
  have aux (s t : ℕ) (hs : 0 < s) (hlt : s < t) : a s ≠ a t := by
    by_cases h : t ≤ 3
    · rw [young t h, young s (by omega)]
      omega
    · exact (rule t (by omega)).2.1 s hs hlt
  rcases lt_trichotomy i j with h|h|h
  · exact (aux _ _ hi h he).elim
  · exact h
  · exact (aux _ _ hj h he.symm).elim

lemma escape (B : ℕ) : ∃ N, ∀ j : ℕ, N < j → B < a j := by
  induction B with
  | zero => exact ⟨0, fun _ hj => positive hj⟩
  | succ B ih =>
    obtain ⟨n, h⟩ := ih
    by_cases ex : ∃ i : ℕ, 0 < i ∧ a i = B+1
    · obtain ⟨i,hi,he⟩ := ex
      refine ⟨max i n, fun j hj => ?_⟩
      have := h j (by omega)
      have hn : a j ≠ B+1 := fun e => (show i ≠ j by omega)
        (distinct hi (by omega) (he.trans e.symm))
      omega
    · refine ⟨n, fun j hj => ?_⟩
      have := h j hj
      have hn : a j ≠ B+1 := fun e => ex ⟨j,by omega,e⟩
      omega

/-- Prime factors of the terms are unbounded. -/
lemma big_exists (p : ℕ) (hp : p.Prime) :
    ∃ i, 0 < i ∧ ∃ q : ℕ, q.Prime ∧ p < q ∧ q ∣ a i := by
  obtain ⟨q,hq,hq'⟩ := Nat.exists_infinite_primes (p+1)
  obtain ⟨n,hn⟩ := escape (p*q)
  obtain ⟨d,hd,hs,_,hdv,hg⟩ := (rule (n+4) (by omega)).2.2
  by_cases hc : p < d
  · exact ⟨n+4, by omega,d,hs.elim (fun e => by have := hp.two_le; omega) (fun h => h.1),hc,hdv⟩
  have hl : d*q < a (n+4) := lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega : d ≤ p))
    (hn _ (by omega))
  obtain ⟨i,hi,_,e⟩ := hg _ (Nat.mul_pos hd hq'.pos) (dvd_mul_right _ _) hl
  exact ⟨i,hi,q,hq',by omega,by rw [e]; exact dvd_mul_left _ _⟩

/-- An earlier small p-multiple strictly precedes the very first
term with a factor larger than p. -/
lemma anchor {p : ℕ} (hp : p.Prime) :
    ∃ b : ℕ, 2 ≤ b ∧ p ∣ a b ∧ a b < p*p ∧
      ∀ i, 0 < i → (∃ q : ℕ, q.Prime ∧ p < q ∧ q ∣ a i) → b < i := by
  classical
  let P := fun i => 0 < i ∧ ∃ q : ℕ, q.Prime ∧ p < q ∧ q ∣ a i
  have hx : ∃ i, P i := big_exists p hp
  let j := Nat.find hx
  obtain ⟨hj,q,hq,hpq,hqj⟩ := (show P j from Nat.find_spec hx)
  have upper : p < a j := hpq.trans_le (Nat.le_of_dvd (positive hj) hqj)
  have high (s : ℕ) (s1 : 0 < s) (s2 : s < j) (r : ℕ) (hr : r.Prime) (hrd : r ∣ a s) :
      r ≤ p := le_of_not_gt (fun h => Nat.find_min hx s2 ⟨s1,r,hr,h,hrd⟩)
  have pp := hp.two_le
  have pre : ∃ b, 0 < b ∧ b < j ∧ p ∣ a b ∧ a b < p*p := by
    by_cases hj3 : j ≤ 3
    · rw [young j hj3] at upper
      refine ⟨p,hp.pos,upper,?_,?_⟩ <;> rw [young p (by omega)]
      nlinarith
    obtain ⟨d,hd,hs,_,hdv,hg⟩ := (rule j (by omega)).2.2
    have hdp : d ≤ p := hs.elim (fun e => by omega)
      (fun h => high (j-2) (by omega) (by omega) d h.1 h.2.1)
    have cop : Nat.Coprime q d := hq.coprime_iff_not_dvd.mpr
      (fun h => hpq.not_ge ((Nat.le_of_dvd hd h).trans hdp))
    have he : d*q ≤ a j := Nat.le_of_dvd (positive hj)
      (cop.symm.mul_dvd_of_dvd_of_dvd hdv hqj)
    by_cases hd' : d = p
    · obtain ⟨i,hi,hij,h⟩ := hg p hp.pos (hd' ▸ dvd_refl _) upper
      exact ⟨i,hi,hij,by rw [h],by rw [h]; nlinarith⟩
    have hl := (Nat.mul_lt_mul_of_pos_left hpq hd).trans_le he
    obtain ⟨i,hi,hij,h⟩ := hg _ (Nat.mul_pos hd hp.pos) (dvd_mul_right _ _) hl
    exact ⟨i,hi,hij,by rw [h]; exact dvd_mul_left _ _,
      by rw [h]; exact Nat.mul_lt_mul_of_pos_right (by omega) hp.pos⟩
  obtain ⟨b,hb,hbj,hdiv,hlt⟩ := pre
  have hb2 : 2 ≤ b := by
    by_contra! h
    rw [young b (by omega)] at hdiv
    have := Nat.le_of_dvd hb hdiv
    omega
  exact ⟨b,hb2,hdiv,hlt,fun i hi h => hbj.trans_le (Nat.find_min' hx ⟨hi,h⟩)⟩

/-- Until p first shares a term with a larger prime, it cannot be absent
for two consecutive turns following any hit. -/
lemma forceGap {p b j : ℕ} (hp : p.Prime) (hb : 2 ≤ b) (hbp : p ∣ a b)
    (hj : b < j) (hj0 : ¬ p ∣ a j)
    (clean : ∀ i : ℕ, 0 < i → i < j → p ∣ a i → ∀ q : ℕ, q.Prime → q ∣ a i → q ≤ p) :
    p ∣ a (j+1) ∧ ∀ v, 0 < v → p ∣ v → v < a (j+1) → ∃ i, 0 < i ∧ i < j+1 ∧ a i = v := by
  have jump (i : ℕ) (hi : b < i) (hle : i ≤ j) (h1 : p ∣ a (i-1)) (h2 : ¬ p ∣ a i) :
      p ∣ a (i+1) ∧ ∀ v, 0 < v → p ∣ v → v < a (i+1) → ∃ t, 0 < t ∧ t < i+1 ∧ a t = v := by
    obtain ⟨d,hd,hs,hm,hdv,hg⟩ := (rule (i+1) (by omega)).2.2
    rw [show i+1-2=i-1 by omega, Nat.add_sub_cancel] at hs hm
    have hlow := hm p hp (positive (by omega)).ne' h1 h2
    have hu : d ≤ p := hs.elim (fun h => by have := hp.two_le; omega)
      (fun h => clean (i-1) (by omega) (by omega) h1 d h.1 h.2.1)
    exact le_antisymm hu hlow ▸ And.intro hdv hg
  have pair : ∀ i, b < i → i ≤ j → p ∣ a (i-1) ∨ p ∣ a i := by
    intro i
    induction i with
    | zero => omega
    | succ i ih =>
      intro hi hle
      rw [Nat.add_sub_cancel]
      by_cases h : b = i
      · exact Or.inl (h ▸ hbp)
      by_cases hd : p ∣ a i
      · exact Or.inl hd
      exact Or.inr (jump i (by omega) (by omega) ((ih (by omega) (by omega)).resolve_right hd) hd).1
  exact jump j hj le_rfl ((pair j hj le_rfl).resolve_right hj0) hj0

/-- Some term pairs p with a prime larger than p. Otherwise every d times
p times q, for fixed prime q > p, would remain available. Eventually the
chosen divisors would all exceed p, leaving two consecutive p-free terms. -/
lemma mixed_exists {p : ℕ} (hp : p.Prime) :
    ∃ i, 0 < i ∧ p ∣ a i ∧ ∃ q : ℕ, q.Prime ∧ p < q ∧ q ∣ a i := by
  by_contra missing
  obtain ⟨q,hq,hqp⟩ := Nat.exists_infinite_primes (p+1)
  obtain ⟨b,hb,hbp,_,_⟩ := anchor hp
  obtain ⟨n,hn⟩ := escape (p*(p*q))
  have clean (i : ℕ) (hi : 0 < i) (h : p ∣ a i) (r : ℕ) (hr : r.Prime) (hd : r ∣ a i) :
      r ≤ p := le_of_not_gt (fun hl => missing ⟨i,hi,h,r,hr,hl,hd⟩)
  have late (j : ℕ) (hj : n+4 ≤ j) : ¬ p ∣ a j := by
    intro hy
    obtain ⟨d,hd,hs,_,hdv,hg⟩ := (rule j (by omega)).2.2
    have hdp : d ≤ p := hs.elim (fun h => by have := hp.two_le; omega)
      (fun h => clean j (by omega) hy d h.1 hdv)
    have hlt := lt_of_le_of_lt (Nat.mul_le_mul_right (p*q) hdp) (hn j (by omega))
    obtain ⟨i,hi,_,hv⟩ := hg _ (Nat.mul_pos hd (Nat.mul_pos hp.pos hqp.pos)) (dvd_mul_right _ _) hlt
    have hfac : p ∣ a i ∧ q ∣ a i := by
      rw [hv]
      exact ⟨dvd_mul_of_dvd_right (dvd_mul_right _ _) _, dvd_mul_of_dvd_right (dvd_mul_left _ _) _⟩
    exact missing ⟨i,hi,hfac.1,q,hqp,hq,hfac.2⟩
  let j := n+4+b
  have hf := forceGap hp hb hbp (show b < j by unfold j; omega)
    (late j (by unfold j; omega)) (fun i hi _ => clean i hi)
  exact late (j+1) (by unfold j; omega) hf.1

/-- If a product contains p and a larger prime q and was selected by
a prime d different from p, isolate a p-free multiple u of d and q. -/
lemma strip {p q d z : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (hd : d.Prime) (hdp : d ≠ p) (hpz : p ∣ z) (hqz : q ∣ z) (hdz : d ∣ z) :
    ∃ u : ℕ, 0 < u ∧ d ∣ u ∧ q ∣ u ∧ ¬ p ∣ u ∧ u*p ∣ z := by
  have hpq' : ¬ p ∣ q := (Nat.prime_dvd_prime_iff_eq hp hq).not.mpr hpq.ne
  have hpd' : ¬ p ∣ d := (Nat.prime_dvd_prime_iff_eq hp hd).not.mpr (Ne.symm hdp)
  suffices h : ∃ u : ℕ, 0 < u ∧ d ∣ u ∧ q ∣ u ∧ ¬ p ∣ u ∧ u ∣ z by
    obtain ⟨u,hu,hdu,hqu,hpu,huz⟩ := h
    exact ⟨u,hu,hdu,hqu,hpu,(hp.coprime_iff_not_dvd.mpr hpu).symm.mul_dvd_of_dvd_of_dvd huz hpz⟩
  by_cases eq : d = q
  · exact ⟨q,hq.pos,by rw [eq],dvd_refl _,hpq',hqz⟩
  exact ⟨d*q,Nat.mul_pos hd.pos hq.pos,dvd_mul_right _ _,dvd_mul_left _ _,
    fun h => (hp.dvd_mul.mp h).elim hpd' hpq', Nat.Prime.dvd_mul_of_dvd_ne eq hd hq hdz hqz⟩

/-- A multiple of a small divisor below the corresponding product with p
cannot contain a prime factor exceeding p. -/
lemma factor_le_of_bound {p d i : ℕ} (hd : 0 < d) (hdp : d ≤ p) (hi : 0 < i)
    (hdiv : d ∣ a i) (hbound : a i ≤ d*p) (q : ℕ) (hq : q.Prime) (hqi : q ∣ a i) :
    q ≤ p := by
  by_contra! h
  have hcop : Nat.Coprime q d := hq.coprime_iff_not_dvd.mpr
    (fun hqd => h.not_ge ((Nat.le_of_dvd hd hqd).trans hdp))
  have hprod : d*q ≤ a i :=
    Nat.le_of_dvd (positive hi) (hcop.symm.mul_dvd_of_dvd_of_dvd hdiv hqi)
  exact (Nat.mul_lt_mul_of_pos_left h hd).not_ge (hprod.trans hbound)

/-- The first two hits of p occur before any larger prime enters. Both hits
are at most p². -/
lemma twoAnchors {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) :
    ∃ b c : ℕ, 3 ≤ b ∧ b < c ∧ p ∣ a b ∧ p ∣ a c ∧ a b ≤ p*p ∧ a c ≤ p*p ∧
      ∀ i, 0 < i → (∃ q : ℕ, q.Prime ∧ p < q ∧ q ∣ a i) → c < i := by
  classical
  obtain ⟨b₀,hb₀,hpb₀,_,hfirst₀⟩ := anchor hp
  have ex : ∃ i, 0 < i ∧ p ∣ a i := ⟨b₀, by omega, hpb₀⟩
  let b := Nat.find ex
  obtain ⟨hbpos,hbp⟩ := (show 0 < b ∧ p ∣ a b from Nat.find_spec ex)
  have hbefore (i : ℕ) (hi : 0 < i) (hib : i < b) : ¬ p ∣ a i :=
    fun h => Nat.find_min ex hib ⟨hi,h⟩
  have hble : b ≤ b₀ :=
    Nat.find_min' ex (show 0 < b₀ ∧ p ∣ a b₀ from ⟨by omega,hpb₀⟩)
  have hfirst (i : ℕ) (hi : 0 < i) (h : ∃ q : ℕ, q.Prime ∧ p < q ∧ q ∣ a i) :
      b < i := hble.trans_lt (hfirst₀ i hi h)
  have small (i : ℕ) (hi : 0 < i) (hib : i ≤ b) (q : ℕ) (hq : q.Prime)
      (hd : q ∣ a i) : q ≤ p :=
    le_of_not_gt (fun h => (hfirst i hi ⟨q,hq,h,hd⟩).not_ge hib)
  have hb3 : 3 ≤ b := by
    by_contra! h
    have hle := Nat.le_of_dvd (positive hbpos) hbp
    rw [young b (by omega)] at hle
    omega
  have freshBefore (v : ℕ) (hv : p ∣ v) :
      ¬ ∃ i, 0 < i ∧ i < b ∧ a i = v := by
    rintro ⟨i,hi,hib,he⟩
    exact hbefore i hi hib (he.symm ▸ hv)
  have hboundB : a b ≤ p*p := by
    by_cases h : b ≤ 3
    · rw [young b h]
      exact (h.trans hp3).trans (Nat.le_mul_of_pos_left _ hp.pos)
    obtain ⟨d,hd,hs,_,_,hg⟩ := (rule b (by omega)).2.2
    have hdp : d ≤ p := hs.elim (fun h => by omega)
      (fun h => small (b-2) (by omega) (by omega) d h.1 h.2.1)
    have hle : a b ≤ d*p := by
      by_contra! hlt
      exact freshBefore _ (dvd_mul_left _ _)
        (hg _ (Nat.mul_pos hd hp.pos) (dvd_mul_right _ _) hlt)
    exact hle.trans (Nat.mul_le_mul_right p hdp)
  obtain ⟨e,hepos,hes,hemax,hediv,hegreedy⟩ := (rule (b+1) (by omega)).2.2
  rw [show b+1-2 = b-1 by omega, Nat.add_sub_cancel] at hes hemax
  have hep : e ≤ p := hes.elim (fun h => by omega)
    (fun h => small (b-1) (by omega) (by omega) e h.1 h.2.1)
  have hneB : a b ≠ e*p := by
    intro heq
    rcases hes with h | ⟨_,_,hen⟩
    · have hbp' : a b = p := by simpa [h] using heq
      have hprev : a (b-1) ≠ 1 := by
        intro heq'
        have hi : b-1 = 1 := distinct (by omega) (by decide : 0 < (1 : ℕ))
          (heq'.trans (young 1 (by decide)).symm)
        omega
      obtain ⟨q,hq,hqd⟩ := Nat.exists_prime_and_dvd hprev
      have hqp : q ≠ p := fun heq' => hbefore (b-1) (by omega) (by omega) (heq' ▸ hqd)
      have hqn : ¬ q ∣ a b := by
        rw [hbp']
        exact (Nat.prime_dvd_prime_iff_eq hq hp).not.mpr hqp
      have hqe := hemax q hq (positive (show 0 < b-1 by omega)).ne' hqd hqn
      have hq2 := hq.two_le
      omega
    · exact hen (heq.symm ▸ (dvd_mul_right e p))
  have hboundNext : a (b+1) ≤ e*p := by
    by_contra! hlt
    obtain ⟨i,hi,hib,heq⟩ := hegreedy _ (Nat.mul_pos hepos hp.pos) (dvd_mul_right _ _) hlt
    by_cases h : i = b
    · exact hneB (h ▸ heq)
    · exact freshBefore _ (dvd_mul_left _ _) ⟨i,hi,by omega,heq⟩
  have firstNext (i : ℕ) (hi : 0 < i) (h : ∃ q : ℕ, q.Prime ∧ p < q ∧ q ∣ a i) :
      b+1 < i := by
    have hb' := hfirst i hi h
    by_contra! hb''
    have eq : i = b+1 := by omega
    obtain ⟨q,hq,hpq,hqi⟩ := h
    exact hpq.not_ge
      (factor_le_of_bound hepos hep (by omega) hediv hboundNext q hq (eq ▸ hqi))
  by_cases hnext : p ∣ a (b+1)
  · exact ⟨b,b+1,hb3,by omega,hbp,hnext,hboundB,
      hboundNext.trans (Nat.mul_le_mul_right p hep),firstNext⟩
  obtain ⟨hdiv,greedy⟩ := forceGap hp (show 2 ≤ b by omega) hbp
    (show b < b+1 by omega) hnext (fun i hi hib _ => small i hi (by omega))
  have fresh (v : ℕ) (hv : p ∣ v) (hne : a b ≠ v) :
      ¬ ∃ i, 0 < i ∧ i < (b+1)+1 ∧ a i = v := by
    rintro ⟨i,hi,hib,heq⟩
    by_cases h : i = b
    · exact hne (h ▸ heq)
    by_cases h' : i = b+1
    · exact hnext (h' ▸ (heq.symm ▸ hv))
    exact freshBefore v hv ⟨i,hi,by omega,heq⟩
  have bound (v : ℕ) (hv : 0 < v) (hvp : p ∣ v) (hne : a b ≠ v) :
      a ((b+1)+1) ≤ v := by
    by_contra! hlt
    exact fresh v hvp hne (greedy v hv hvp hlt)
  have hboundLast : a ((b+1)+1) ≤ p*p := by
    by_cases h : a b = p
    · have hne : a b ≠ p*2 := by rw [h]; omega
      exact (bound _ (Nat.mul_pos hp.pos (by decide)) (dvd_mul_right _ _) hne).trans
        (Nat.mul_le_mul_left p (by omega))
    · exact (bound p hp.pos (dvd_refl _) h).trans (Nat.le_mul_of_pos_left _ hp.pos)
  refine ⟨b,(b+1)+1,hb3,by omega,hbp,hdiv,hboundB,hboundLast,?_⟩
  intro i hi h
  have hb' := firstNext i hi h
  by_contra! hb''
  have eq : i = (b+1)+1 := by omega
  obtain ⟨q,hq,hpq,hqi⟩ := h
  exact hpq.not_ge
    (factor_le_of_bound hp.pos le_rfl (by omega) hdiv hboundLast q hq (eq ▸ hqi))

/-- There are only p positive multiples of p below p(p+1). -/
lemma noRoom {p : ℕ} (hp : p.Prime) (f : ℕ → ℕ)
    (good : ∀ k, k < p+1 → 0 < f k ∧ p ∣ f k ∧ f k < p*(p+1))
    (inj : ∀ i j, i < p+1 → j < p+1 → f i = f j → i = j) : False := by
  let g := fun k => f k / p - 1
  have bound (k : ℕ) (hk : k < p+1) : 0 < f k / p ∧ f k / p < p+1 := by
    obtain ⟨hpos,hd,hlt⟩ := good k hk
    exact ⟨Nat.div_pos (Nat.le_of_dvd hpos hd) hp.pos,
      (Nat.div_lt_iff_lt_mul hp.pos).mpr (by simpa [Nat.mul_comm] using hlt)⟩
  have hcard : (Finset.range p).card < (Finset.range (p+1)).card := by
    simp only [Finset.card_range]
    omega
  have maps : Set.MapsTo g (↑(Finset.range (p+1))) (↑(Finset.range p)) := by
    intro x hx
    have := bound x (Finset.mem_range.mp hx)
    apply Finset.mem_range.mpr
    unfold g
    omega
  obtain ⟨x,hx,y,hy,hne,he⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard maps
  have hx' := Finset.mem_range.mp hx
  have hy' := Finset.mem_range.mp hy
  have eq : f x / p = f y / p := by
    have := (bound x hx').1
    have ht := (bound y hy').1
    unfold g at he
    omega
  apply hne
  apply inj x y hx' hy'
  exact (Nat.div_mul_cancel (good x hx').2.1).symm.trans
    ((congrArg (· * p) eq).trans (Nat.div_mul_cancel (good y hy').2.1))

lemma primeGap {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hp3 : 3 ≤ p) (hpq : p < q) :
    p+1 < q := by
  have hpOdd := hp.mod_two_eq_one_iff_ne_two.mpr (by omega)
  have hqOdd := hq.mod_two_eq_one_iff_ne_two.mpr (by omega)
  omega

/-- Before the first term with factors p and q > p, every positive
multiple of an odd prime p up to p(p+1) has appeared. -/
theorem beforeMix {p t : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (ht : 0 < t) (hpt : p ∣ a t)
    (large : ∃ q : ℕ, q.Prime ∧ p < q ∧ q ∣ a t)
    (clean : ∀ i : ℕ, 0 < i → i < t → p ∣ a i → ∀ q : ℕ, q.Prime → q ∣ a i → q ≤ p)
    (m : ℕ) (hm : 0 < m) (hmp : m ≤ p+1) :
    ∃ i, 0 < i ∧ i < t ∧ a i = p*m := by
  classical
  by_contra miss
  obtain ⟨q,hq,hpq,hqt⟩ := large
  have hp2 : p*(p+1) < a t := (Nat.mul_lt_mul_of_pos_left (primeGap hp hq hp3 hpq) hp.pos).trans_le
    (Nat.le_of_dvd (positive ht) (Nat.Prime.dvd_mul_of_dvd_ne hpq.ne hp hq hpt hqt))
  have hpSq : p*p < p*(p+1) := Nat.mul_lt_mul_of_pos_left (by omega) hp.pos
  have ht4 : 4 ≤ t := by
    by_contra! h
    have hle := Nat.le_of_dvd (positive ht) hqt
    rw [young t (by omega)] at hle
    omega
  obtain ⟨d,hd,hs,_,hdz,hg⟩ := (rule t ht4).2.2
  have hmb := Nat.mul_le_mul_left p hmp
  have hn : ¬ d ∣ p := fun h => miss
    (hg _ (Nat.mul_pos hp.pos hm) (dvd_mul_of_dvd_left h m) (hmb.trans_lt hp2))
  obtain ⟨hdp,_,hprev⟩ := hs.resolve_left (fun e => hn (e ▸ one_dvd _))
  obtain ⟨u,hu,hdu,hqu,hpu,huz⟩ :=
    strip hp hq hpq hdp (fun e => hn (by rw [e])) hpt hqt hdz
  obtain ⟨b,c,hb,hbc,hbp,hcp,hbs,hcs,first⟩ := twoAnchors hp hp3
  have locate (k : ℕ) : ∃ j, 0 < k → k < p → 0 < j ∧ j+1 < t ∧ a j = u*k := by
    by_cases h : 0 < k ∧ k < p
    · have hl := (Nat.mul_lt_mul_of_pos_left h.2 hu).trans_le (Nat.le_of_dvd (positive ht) huz)
      obtain ⟨j,hj,hjt,he⟩ := hg _ (Nat.mul_pos hu h.1) (dvd_mul_of_dvd_left hdu k) hl
      have hne : j ≠ t-1 := by
        intro hj'
        apply hprev
        rw [← hj', he]
        exact dvd_mul_of_dvd_left hdu _
      exact ⟨j,fun _ _ => ⟨hj,by omega,he⟩⟩
    exact ⟨0,fun h1 h2 => (h ⟨h1,h2⟩).elim⟩
  choose J hJ using locate
  have earlier (k : ℕ) (hk : 0 < k) (hk' : k < p) : c < J k := by
    obtain ⟨hj,_,he⟩ := hJ k hk hk'
    exact first _ hj ⟨q,hq,hpq,by rw [he]; exact dvd_mul_of_dvd_left hqu _⟩
  let F (k : ℕ) := if k = 0 then b else if k = p then c else J k + 1
  have fzero : F 0 = b := by simp [F]
  have fprime : F p = c := by simp [F, hp.pos.ne']
  have finterior (k : ℕ) (hk : 0 < k) (hk' : k < p) : F k = J k+1 := by
    simp [F, hk.ne', hk'.ne]
  have fpos (k : ℕ) : 0 < F k := by
    by_cases h0 : k = 0
    · rw [h0, fzero]
      omega
    by_cases h1 : k = p
    · rw [h1, fprime]
      omega
    simp [F, h0, h1]
  have later (k : ℕ) (hk : 0 < k) (hk' : k < p) : c < F k := by
    rw [finterior k hk hk']
    exact (earlier k hk hk').trans (Nat.lt_succ_self _)
  apply noRoom hp (fun k => a (F k))
  · intro k hkp
    refine ⟨positive (fpos k), ?_⟩
    by_cases hk0 : k = 0
    · rw [hk0, fzero]
      exact ⟨hbp,hbs.trans_lt hpSq⟩
    by_cases hke : k = p
    · rw [hke, fprime]
      exact ⟨hcp,hcs.trans_lt hpSq⟩
    have hk : 0 < k := by omega
    have hk' : k < p := by omega
    obtain ⟨_,hjt,he⟩ := hJ k hk hk'
    have hfree : ¬ p ∣ a (J k) := by
      rw [he]
      exact fun h => (hp.dvd_mul.mp h).elim hpu (fun dv => hk'.not_ge (Nat.le_of_dvd hk dv))
    obtain ⟨hdiv,greedy⟩ := forceGap hp (show 2 ≤ b by omega) hbp
      (hbc.trans (earlier k hk hk')) hfree (fun i hi hij => clean i hi (by omega))
    rw [finterior k hk hk']
    refine ⟨hdiv,?_⟩
    have hlt : a (J k+1) < p*m := by
      rcases lt_trichotomy (a (J k+1)) (p*m) with h|h|h
      · exact h
      · exact (miss ⟨_,Nat.succ_pos _,hjt,h⟩).elim
      obtain ⟨i,hi,hil,hv⟩ := greedy _ (Nat.mul_pos hp.pos hm) (dvd_mul_right _ _) h
      exact (miss ⟨i,hi,hil.trans hjt,hv⟩).elim
    exact hlt.trans_le hmb
  · have boundary (k : ℕ) (hk : k < p+1) (hn : ¬ (0 < k ∧ k < p)) :
        (k = 0 ∧ F k = b) ∨ (k = p ∧ F k = c) := by
      by_cases h : k = 0
      · exact Or.inl ⟨h,by rw [h, fzero]⟩
      have h' : k = p := by omega
      exact Or.inr ⟨h',by rw [h', fprime]⟩
    intro i j hi hj he
    have eq := distinct (fpos i) (fpos j) he
    by_cases hi' : 0 < i ∧ i < p
    · by_cases hj' : 0 < j ∧ j < p
      · rw [finterior i hi'.1 hi'.2, finterior j hj'.1 hj'.2] at eq
        have je : J i = J j := by omega
        obtain ⟨_,_,e1⟩ := hJ i hi'.1 hi'.2
        obtain ⟨_,_,e2⟩ := hJ j hj'.1 hj'.2
        exact Nat.eq_of_mul_eq_mul_left hu (e1.symm.trans ((congrArg a je).trans e2))
      have h := later i hi'.1 hi'.2
      rcases boundary j hj hj' with ⟨_,hjb⟩ | ⟨_,hjc⟩ <;> omega
    by_cases hj' : 0 < j ∧ j < p
    · have h := later j hj'.1 hj'.2
      rcases boundary i hi hi' with ⟨_,hib⟩ | ⟨_,hic⟩ <;> omega
    rcases boundary i hi hi' with ⟨hi0,hib⟩ | ⟨hip,hic⟩ <;>
      rcases boundary j hj hj' with ⟨hj0,hjb⟩ | ⟨hjp,hjc⟩ <;> omega

theorem column {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (m : ℕ) (hm : 0 < m) (hmp : m ≤ p+1) :
    ∃ i, 0 < i ∧ a i = p*m := by
  classical
  have ex := mixed_exists hp
  obtain ⟨ht,hpt,hbig⟩ := Nat.find_spec ex
  have hclean (i : ℕ) (hi : 0 < i) (hit : i < Nat.find ex) (hd : p ∣ a i)
      (q : ℕ) (hq : q.Prime) (hdiv : q ∣ a i) : q ≤ p :=
    le_of_not_gt (fun h => Nat.find_min ex hit ⟨hi,hd,q,hq,h,hdiv⟩)
  obtain ⟨i,h,_,hv⟩ := beforeMix hp hp3 ht hpt hbig hclean m hm hmp
  exact ⟨i,h,hv⟩

/-!
It remains to compare the order of occurrence of two sparse families.
A power of two fills the even initial segment up to it. On a column p
already known through k, look for a dyadic multiple farther along that
column which overtakes a smaller even number. It cannot have been selected
by a free turn or by the even driver, so it fills the column through k+1.
-/

/-- Arbitrarily large powers of two occur. -/
def H1 : Prop :=
  ∀ B : ℕ, ∃ i e : ℕ, 0 < i ∧ B < 2^e ∧ a i = 2^e

/-- After any covered initial segment through at least p+1, the dyadic
multiples of an odd prime p, if all present, supply an inversion farther
out against a smaller even number. The missing even number is measured
at the time of the inversion, not at the end of the infinite sequence. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 3 ≤ p →
    (∀ e : ℕ, 0 < e → ∃ i : ℕ, 0 < i ∧ a i = p * 2^e) →
    ∀ k : ℕ, p+1 ≤ k →
    (∀ m : ℕ, 0 < m → m ≤ k → ∃ i : ℕ, 0 < i ∧ a i = p*m) →
    ∃ i e b : ℕ, 0 < i ∧ k < 2^e ∧ a i = p * 2^e ∧
      0 < b ∧ 2 ∣ b ∧ b < a i ∧ ∀ j : ℕ, 0 < j → j < i → a j ≠ b

lemma evenColumn (h1 : H1) (m : ℕ) (hm : 0 < m) (he : 2 ∣ m) :
    ∃ i : ℕ, 0 < i ∧ a i = m := by
  obtain ⟨i,e,hi,hb,ha⟩ := h1 (m+3)
  have hi4 : 4 ≤ i := by
    by_contra! h
    rw [young i (by omega)] at ha
    omega
  obtain ⟨d,_,hd,_,hdv,hg⟩ := (rule i hi4).2.2
  have hdm : d ∣ m := by
    rcases hd with h | ⟨hp,_,_⟩
    · rw [h]; exact one_dvd _
    · rw [ha] at hdv
      exact (hp.dvd_of_dvd_pow hdv).trans he
  obtain ⟨j,hj,_,hjv⟩ := hg m hm hdm (by omega)
  exact ⟨j,hj,hjv⟩

lemma oddColumn (h1 : H1) (h2 : H2) {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (k : ℕ) (m : ℕ) (hm : 0 < m) (hmk : m ≤ k) :
    ∃ i : ℕ, 0 < i ∧ a i = p*m := by
  induction k generalizing m with
  | zero => omega
  | succ k ih =>
    by_cases small : m ≤ p+1
    · exact column hp hp3 m hm small
    by_cases old : m ≤ k
    · exact ih m hm old
    have grid (e : ℕ) (he : 0 < e) : ∃ i : ℕ, 0 < i ∧ a i = p * 2^e :=
      evenColumn h1 _ (Nat.mul_pos hp.pos (pow_pos (by decide : 0 < (2:ℕ)) _))
        (dvd_mul_of_dvd_right (dvd_pow_self 2 he.ne') _)
    obtain ⟨i,e,b,hi,hk,ha,hb,hb2,hlt,miss⟩ := h2 p hp hp3 grid k (by omega) ih
    have hle : p*m ≤ a i := by
      rw [ha]
      exact Nat.mul_le_mul_left p (by omega)
    rcases hle.eq_or_lt with heq | hlt'
    · exact ⟨i,hi,heq.symm⟩
    have hi4 : 4 ≤ i := by
      have hbig := Nat.le_mul_of_pos_left m hp.pos
      by_contra! h
      rw [young i (by omega)] at hlt'
      omega
    obtain ⟨d,_,hd,_,hdv,hg⟩ := (rule i hi4).2.2
    have nd : ¬ d ∣ b := by
      intro h
      obtain ⟨j,hj,hji,hv⟩ := hg b hb h hlt
      exact miss j hj hji hv
    have hdp : d ∣ p := by
      rcases hd with h | ⟨hprime,_,_⟩
      · rw [h]; exact one_dvd _
      rw [ha] at hdv
      exact (hprime.dvd_mul.mp hdv).resolve_right
        (fun h => nd ((hprime.dvd_of_dvd_pow h).trans hb2))
    obtain ⟨j,hj,_,hv⟩ := hg _ (Nat.mul_pos hp.pos hm) (dvd_mul_of_dvd_left hdp m) hlt'
    exact ⟨j,hj,hv⟩

theorem main : H1 → H2 → OMA.R_oeis_a362631_R1.H1 := by
  intro h1 h2 n hn
  by_cases one : n = 1
  · exact ⟨1,by decide,(young 1 (by decide)).trans one.symm⟩
  have hp := Nat.minFac_prime one
  have hd := Nat.minFac_dvd n
  rcases hp.two_le.eq_or_lt with h | h
  · exact evenColumn h1 n hn (h.symm ▸ hd)
  obtain ⟨m,hm⟩ := hd
  have hmpos : 0 < m := Nat.pos_of_ne_zero (fun he => by simp [he] at hm; omega)
  obtain ⟨i,hi,hv⟩ := oddColumn h1 h2 hp h m m hmpos le_rfl
  exact ⟨i,hi,hv.trans hm.symm⟩

end OMA.R_oeis_a362631_R1_H1_R3
