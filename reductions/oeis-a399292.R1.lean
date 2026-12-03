import OMAStatements.S_oeis_a399292

-- Credit: @Air-crypto

/-!
# A399292: finite maximization and prime translates

The missed residue classes and the Chinese remainder theorem provide a block
of 2n excluded integers within one primorial period. This bounds every
admissible span by the product of primes at most 2n+1, and the finite set of
possible spans has a maximum. Any prime translate of a maximizing pattern
can be filled with all intervening primes, since insertion only shortens
gaps and sufficiently far-out offsets remain admissible. At gap bound two
the maximum is exactly two, and this case is equivalent to twin primes.
-/

namespace OMA.R_oeis_a399292_R1

open scoped BigOperators

private def Admissible (n : ℕ) {m : ℕ} (t : Fin (m+1) → ℕ) : Prop :=
  StrictMono t ∧
    (∀ i : Fin m, t i.succ - t i.castSucc ≤ 2*n) ∧
    ∀ p : ℕ, p.Prime → ∃ r < p, ∀ i, t i % p ≠ r

private def span {m : ℕ} (t : Fin (m+1) → ℕ) : ℕ := t (Fin.last m) - t 0

/-- An interval of G missing integers cannot lie between the ends of this tuple. -/
private lemma impossible_gap {m G : ℕ} {t : Fin (m+1) → ℕ}
    (hd : ∀ i : Fin m, t i.succ - t i.castSucc ≤ G)
    {s : ℕ} (hs : t 0 < s) (he : s ≤ t (Fin.last m))
    (hmiss : ∀ i, ¬ (s ≤ t i ∧ t i < s+G)) : False := by
  let W (i : ℕ) : Prop := ∃ j : Fin (m+1), j.val = i ∧ s ≤ t j
  let (i : ℕ) : Decidable (W i) := Classical.propDecidable _
  have hex : ∃ i, W i := ⟨m, Fin.last m, rfl, he⟩
  obtain ⟨j,hj,hjt⟩ := Nat.find_spec hex
  have hjpos : 0 < j.val := by
    have hj0 : j ≠ 0 := fun h => (not_le.mpr hs) (h ▸ hjt)
    exact Nat.pos_of_ne_zero (fun hz => hj0 (Fin.ext hz))
  let i : Fin m := ⟨j.val-1, by omega⟩
  have hij : i.succ = j := by
    apply Fin.ext
    change j.val-1+1 = j.val
    omega
  have hlt : (i.castSucc : Fin (m+1)).val < Nat.find hex := by
    change j.val-1 < Nat.find hex
    omega
  have hi : t i.castSucc < s := by
    by_contra! h
    exact Nat.find_min hex hlt ⟨_, rfl, h⟩
  have hhigh : s+G ≤ t j := by
    by_contra! h
    exact hmiss j ⟨hjt,h⟩
  have hgap := hd i
  rw [hij] at hgap
  omega

/-- The omitted residue classes give a uniform block immediately beyond a
tuple's left endpoint, within one primorial period. -/
lemma primorial_bound (n m : ℕ) (t : Fin (m+1) → ℕ) (ht : Admissible n t) :
    span t ≤ primorial (2*n+1) := by
  classical
  rcases ht with ⟨hmono,hgap,havoid⟩
  choose r hr hmiss using havoid
  let S := Nat.primesLE (2*n+1)
  let R (p : ℕ) := if h : Nat.Prime p then r p h else 0
  let start := t 0
  let residue (p : ℕ) := R p + p - start % p
  have hpp : Set.Pairwise (↑S : Set ℕ) (fun p q => p.Coprime q) := by
    intro p hp q hq hpq
    exact (Nat.coprime_primes (Nat.prime_of_mem_primesLE hp)
      (Nat.prime_of_mem_primesLE hq)).mpr hpq
  have hpz : ∀ p ∈ S, p ≠ 0 := fun p hp => (Nat.prime_of_mem_primesLE hp).ne_zero
  let z := Nat.chineseRemainderOfFinset residue id S hpz hpp
  have hz : z.val < primorial (2*n+1) := by
    have h := Nat.chineseRemainderOfFinset_lt_prod residue id hpz hpp
    change z.val < ∏ p ∈ S, p at h
    rwa [primorial_eq_prod_primesLE]
  have shift (p : ℕ) (hp : p ∈ S) : start + z.val ≡ R p [MOD p] := by
    have hp' : 0 < p := (Nat.prime_of_mem_primesLE hp).pos
    have hr' : start%p < p := Nat.mod_lt _ hp'
    have he : start%p + residue p = R p+p := by
      dsimp [residue]
      omega
    calc
      _ ≡ start%p + residue p [MOD p] := (Nat.mod_modEq _ _).symm.add (z.property p hp)
      _ = R p+p := he
      _ ≡ R p [MOD p] := Nat.modEq_add_modulus_iff.mp (Nat.ModEq.rfl)
  have avoid_interval (i : Fin (m+1)) (hd : start+z.val+2 ≤ t i)
      (hu : t i < start+z.val+2+2*n) : False := by
    let d := t i - (start+z.val)
    have hd2 : 2 ≤ d := by dsimp [d]; omega
    have hdtop : d ≤ 2*n+1 := by dsimp [d]; omega
    let p := d.minFac
    have hp : p.Prime := Nat.minFac_prime (by omega : d ≠ 1)
    have hdp : p ∣ d := Nat.minFac_dvd d
    have hple : p ≤ 2*n+1 := (Nat.le_of_dvd (by omega : 0 < d) hdp).trans hdtop
    have hpS : p ∈ S := Nat.mem_primesLE.mpr ⟨hple,hp⟩
    have hz' : d ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.mpr hdp
    have hsum := (shift p hpS).add hz'
    have htEq : start+z.val+d = t i := by dsimp [d]; omega
    rw [htEq, add_zero] at hsum
    change t i % p = R p % p at hsum
    have heq : R p = r p hp := dif_pos hp
    rw [heq, Nat.mod_eq_of_lt (hr p hp)] at hsum
    exact hmiss p hp i hsum
  by_contra! hb
  have he : start+z.val+2 ≤ t (Fin.last m) := by
    dsimp [span,start] at *
    omega
  exact impossible_gap hgap (by dsimp [start]; omega) he
    (fun i hi => avoid_interval i hi.1 hi.2)

private def spanSet (n : ℕ) : Set ℕ :=
  {M | ∃ (m : ℕ) (t : Fin (m+1) → ℕ), Admissible n t ∧ span t = M}

lemma maximum_exists (n : ℕ) : ∃ M : ℕ, IsGreatest (spanSet n) M := by
  classical
  let P := primorial (2*n+1)
  let S := (Finset.range (P+1)).filter fun M => M ∈ spanSet n
  have hm0 : 0 ∈ spanSet n := by
    refine ⟨0, fun _ : Fin 1 => 0, ⟨?_, ?_, ?_⟩, by rfl⟩
    · intro i j hij
      exact False.elim (by omega : False)
    · intro i
      exact Fin.elim0 i
    · intro q hq
      exact ⟨1, hq.one_lt, fun i => by simp⟩
  have hS : ∀ M, M ∈ S ↔ M ∈ spanSet n := by
    intro M
    change M ∈ (Finset.range (P+1)).filter (fun M => M ∈ spanSet n) ↔ _
    rw [Finset.mem_filter, Finset.mem_range]
    constructor
    · exact And.right
    · intro h
      obtain ⟨m,t,ht,he⟩ := h
      exact ⟨by rw [← he]; exact Nat.lt_succ_of_le (primorial_bound n m t ht), ⟨m,t,ht,he⟩⟩
  have hne : S.Nonempty := ⟨0,(hS 0).mpr hm0⟩
  exact ⟨S.max' hne, (hS _).mp (Finset.max'_mem _ _),
    fun x hx => Finset.le_max' _ _ ((hS x).mpr hx)⟩

private lemma admissible_prime_offsets {n M p m : ℕ} {t : Fin (m+1) → ℕ}
    (hp : M+1 < p) (hmono : StrictMono t)
    (hgap : ∀ i : Fin m, t i.succ - t i.castSucc ≤ 2*n)
    (hbound : ∀ i, t i ≤ M) (hprime : ∀ i, (p+t i).Prime) :
    Admissible n t := by
  refine ⟨hmono,hgap,?_⟩
  intro q hq
  by_cases hlt : q < p
  · let r := (q - p % q) % q
    refine ⟨r,Nat.mod_lt _ hq.pos,?_⟩
    intro i he
    have heq : (p+t i) ≡ 0 [MOD q] := by
      have hsum : (p+t i) ≡ p%q + (q-p%q) [MOD q] :=
        (Nat.mod_modEq _ _).symm.add (by
          change t i ≡ q-p%q [MOD q]
          exact (show t i % q = (q-p%q)%q from he))
      rw [Nat.add_sub_of_le (Nat.mod_lt _ hq.pos).le] at hsum
      exact hsum.trans (by simp [Nat.ModEq])
    have hdvd := Nat.modEq_zero_iff_dvd.mp heq
    have hsame := ((hprime i).dvd_iff_eq hq.ne_one).mp hdvd
    omega
  · refine ⟨M+1, by omega, fun i he => ?_⟩
    rw [Nat.mod_eq_of_lt (by have := hbound i; omega)] at he
    have := hbound i
    omega

private lemma fill_offsets {n M p m : ℕ} {t : Fin (m+1) → ℕ}
    (hp : M+1 < p) (ht : Admissible n t) (hzero : t 0 = 0)
    (hM : span t = M) (hprime : ∀ i, (p+t i).Prime) :
    ∃ (l : ℕ) (u : Fin (l+1) → ℕ), u 0 = 0 ∧ Admissible n u ∧ span u = M ∧
      ∀ q, (q.Prime ∧ p ≤ q ∧ q ≤ p+M) ↔ ∃ i, q = p+u i := by
  classical
  rcases ht with ⟨hmono,hgap,_⟩
  have htlast : t (Fin.last m) = M := by simpa [span,hzero] using hM
  let S := (Finset.range (M+1)).filter fun u => (p+u).Prime
  have hs (i : ℕ) : i ∈ S ↔ i ≤ M ∧ (p+i).Prime := by simp [S]
  have hmemb (i) : t i ∈ S := (hs _).mpr
    ⟨htlast ▸ hmono.monotone (Fin.le_last i), hprime i⟩
  have h0 : 0 ∈ S := hzero ▸ hmemb 0
  have hmax : M ∈ S := htlast ▸ hmemb (Fin.last m)
  have hcard : 0 < S.card := Finset.card_pos.mpr ⟨0,h0⟩
  let l := S.card - 1
  have heq : S.card = l+1 := by dsimp [l]; omega
  let u := S.orderEmbOfFin heq
  have huinc : StrictMono u := u.strictMono
  have humem (i) : u i ∈ S := S.orderEmbOfFin_mem _ _
  have huv (x : ℕ) (hx : x ∈ S) : ∃ i, u i = x := by
    have h := S.range_orderEmbOfFin heq
    change Set.range u = S at h
    show x ∈ Set.range u
    rw [h]
    exact hx
  have hu0 : u 0 = 0 := by
    obtain ⟨i,hi⟩ := huv 0 h0
    have h := huinc.monotone (Fin.zero_le i)
    omega
  have huM : u (Fin.last l) = M := by
    obtain ⟨i,hi⟩ := huv M hmax
    have h := huinc.monotone (Fin.le_last i)
    have hmb := (hs _).mp (humem (Fin.last l))
    omega
  have hugap (i : Fin l) : u i.succ - u i.castSucc ≤ 2*n := by
    by_contra! h
    apply impossible_gap hgap (s := u i.castSucc + 1)
    · omega
    · have hlast := huinc.monotone (Fin.le_last i.succ)
      omega
    · intro j hj
      obtain ⟨k,hk⟩ := huv (t j) (hmemb j)
      have h₁ : i.castSucc < k := huinc.lt_iff_lt.mp (by omega)
      have h₂ : k < i.succ := huinc.lt_iff_lt.mp (by omega)
      change i.val < k.val at h₁
      change k.val < i.val+1 at h₂
      omega
  refine ⟨l,u,hu0,admissible_prime_offsets hp huinc hugap
    (fun i => ((hs _).mp (humem i)).1) (fun i => ((hs _).mp (humem i)).2),
    by simp [span,huM,hu0],?_⟩
  intro q
  constructor
  · rintro ⟨hpq,hql,hqu⟩
    obtain ⟨i,hi⟩ := huv (q-p) ((hs _).mpr ⟨by omega, by rwa [Nat.add_sub_of_le hql]⟩)
    exact ⟨i,by omega⟩
  · rintro ⟨i,rfl⟩
    exact ⟨((hs _).mp (humem i)).2,by omega,by have := ((hs _).mp (humem i)).1; omega⟩


private lemma offsets_singleton (n : ℕ) : Admissible n (fun _ : Fin 1 => 0) := by
  refine ⟨?_,?_,?_⟩
  · intro i j hij
    exact False.elim (by omega : False)
  · intro i
    exact Fin.elim0 i
  · intro q hq
    exact ⟨1,hq.one_lt,fun i => by simp⟩

private lemma span_zero {m : ℕ} {t : Fin (m+1) → ℕ} (ht : Admissible 0 t) :
    span t = 0 := by
  by_cases hz : m = 0
  · subst m
    have he : Fin.last 0 = (0 : Fin 1) := Fin.ext (by decide)
    simp [span,he]
  · let i : Fin m := ⟨0, Nat.pos_of_ne_zero hz⟩
    have hm := ht.1 (show i.castSucc < i.succ from Fin.castSucc_lt_succ)
    have hg := ht.2.1 i
    omega

private lemma span_twins {m : ℕ} {t : Fin (m+1) → ℕ} (ht : Admissible 1 t) :
    span t ≤ 2 := by
  obtain ⟨r,hr,havoid⟩ := ht.2.2 2 (by decide)
  have sameParity (i) : t i % 2 = t 0 % 2 := by
    have h₁ := havoid i
    have h₂ := havoid 0
    omega
  have stepTwo (i : Fin m) : t i.succ = t i.castSucc+2 := by
    have h₁ := sameParity i.succ
    have h₂ := sameParity i.castSucc
    have h₃ := ht.1 (show i.castSucc < i.succ from Fin.castSucc_lt_succ)
    have h₄ := ht.2.1 i
    omega
  have hsmall : m ≤ 1 := by
    by_contra! hm
    let i : Fin m := ⟨0,by omega⟩
    let j : Fin m := ⟨1,by omega⟩
    have he : i.succ = j.castSucc := rfl
    have h₁ := stepTwo i
    have h₂ := stepTwo j
    rw [← he] at h₂
    obtain ⟨s,hs,hmiss⟩ := ht.2.2 3 (by decide)
    have hh₁ := hmiss i.castSucc
    have hh₂ := hmiss i.succ
    have hh₃ := hmiss j.succ
    omega
  interval_cases m
  · have he : Fin.last 0 = (0 : Fin 1) := Fin.ext (by decide)
    simp [span,he]
  · have h := stepTwo (0 : Fin 1)
    change t (Fin.last 1) = t 0 + 2 at h
    unfold span
    rw [h]
    omega

private def pairOffsets (i : Fin 2) : ℕ := 2*i.val

private lemma pairOffsets_code : Admissible 1 pairOffsets ∧
    pairOffsets 0 = 0 ∧ span pairOffsets = 2 := by
  refine ⟨⟨?_,?_,?_⟩,rfl,rfl⟩
  · intro i j hij
    change i.val < j.val at hij
    change 2*i.val < 2*j.val
    omega
  · intro i
    fin_cases i
    decide
  · intro q hq
    refine ⟨1,hq.one_lt,?_⟩
    intro i
    fin_cases i
    · simp [pairOffsets]
    · change 2 % q ≠ 1
      by_cases he : q = 2
      · simp [he]
      · rw [Nat.mod_eq_of_lt (by have := hq.two_le; omega)]
        decide



/-- Translate an extremizer into the finite window from zero to the primorial. -/
lemma normalized_maximum (n : ℕ) :
    ∃ M : ℕ, M ≤ primorial (2*n+1) ∧ IsGreatest (spanSet n) M ∧
      ∃ (m : ℕ) (u : Fin (m+1) → ℕ),
        Admissible n u ∧ u 0 = 0 ∧ span u = M ∧ ∀ i, u i ≤ primorial (2*n+1) := by
  obtain ⟨M,hmax⟩ := maximum_exists n
  obtain ⟨m,t,ht,hs⟩ := hmax.1
  have hcap : M ≤ primorial (2*n+1) := hs ▸ primorial_bound n m t ht
  let u (i : Fin (m+1)) := t i - t 0
  have h0 (i : Fin (m+1)) : t 0 ≤ t i := ht.1.monotone (Fin.zero_le _)
  have hu0 : u 0 = 0 := Nat.sub_self _
  have hus : span u = M := by simpa [span,u] using hs
  have hadm : Admissible n u := by
    refine ⟨?_,?_,?_⟩
    · intro i j hij
      have hlt := ht.1 hij
      have := h0 i
      dsimp [u]
      omega
    · intro i
      have hgap := ht.2.1 i
      have := h0 i.succ
      have := h0 i.castSucc
      dsimp [u]
      omega
    · intro q hq
      obtain ⟨r,hr,hmiss⟩ := ht.2.2 q hq
      let b := r+q-t 0%q
      refine ⟨b%q,Nat.mod_lt _ hq.pos,?_⟩
      intro i he
      have ht' : t i = t 0+u i := by dsimp [u]; have := h0 i; omega
      have heq : t 0 % q + b = r+q := by
        dsimp [b]
        have := Nat.mod_lt (t 0) hq.pos
        omega
      have hm : t i ≡ r+q [MOD q] := by
        rw [ht',← heq]
        exact (Nat.mod_modEq _ _).symm.add he
      have hm' : t i ≡ r [MOD q] := Nat.modEq_add_modulus_iff.mp hm
      exact hmiss i (by simpa [Nat.ModEq, Nat.mod_eq_of_lt hr] using hm')
  refine ⟨M,hcap,hmax,m,u,hadm,hu0,hus,?_⟩
  intro i
  have h := hadm.1.monotone (Fin.le_last i)
  have hlast : u (Fin.last m) = M := by simpa [span,hu0] using hus
  omega

/-- The case of gap bound two is exactly the infinitude of twin primes. -/
def H1 : Prop := ∀ B : ℕ, ∃ p > B, p.Prime ∧ (p+2).Prime

/-- With the finite maximum supplied, obtain prime translates of a maximizing
pattern. Primes between its elements are allowed. -/
def H2 : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ M : ℕ, IsGreatest (spanSet n) M →
    ∀ B : ℕ, ∃ (p m : ℕ) (t : Fin (m+1) → ℕ),
      B < p ∧ t 0 = 0 ∧ Admissible n t ∧ span t = M ∧ ∀ i, (p+t i).Prime

private def original : Prop :=
  ∀ n : ℕ, ∃ M : ℕ,
    (∀ (m : ℕ) (t : Fin (m+1) → ℕ), Admissible n t → span t ≤ M) ∧
    ∀ B : ℕ, ∃ (p m : ℕ) (t : Fin (m+1) → ℕ),
      B < p ∧ t 0 = 0 ∧ Admissible n t ∧ span t = M ∧
      ∀ q : ℕ, (q.Prime ∧ p ≤ q ∧ q ≤ p+M) ↔ ∃ i, q = p+t i

lemma exact_residual : original ↔ H1 ∧ H2 := by
  constructor
  · intro hf
    constructor
    · intro B
      obtain ⟨M,hcap,hreal⟩ := hf 1
      obtain ⟨hpairs,hz,hs⟩ := pairOffsets_code
      have hlo : 2 ≤ M := hs ▸ hcap 1 pairOffsets hpairs
      obtain ⟨p,m,t,hp,htz,ht,hts,hq⟩ := hreal B
      have hhi : M ≤ 2 := hts ▸ span_twins ht
      have hlast : t (Fin.last m) = 2 := by
        simpa [span,htz,show M = 2 by omega] using hts
      exact ⟨p,hp,((hq p).mpr ⟨0, by simp [htz]⟩).1,
        ((hq (p+2)).mpr ⟨Fin.last m, by rw [hlast]⟩).1⟩
    · intro n hn M hM B
      obtain ⟨N,hcap,hreal⟩ := hf n
      have hlo : M ≤ N := by
        obtain ⟨m,t,ht,hs⟩ := hM.1
        rw [← hs]
        exact hcap m t ht
      obtain ⟨p,m,t,hp,htz,ht,hts,hq⟩ := hreal B
      have hhi : N ≤ M := hM.2 ⟨m,t,ht,hts⟩
      exact ⟨p,m,t,hp,htz,ht,hts.trans (le_antisymm hhi hlo),
        fun i => ((hq (p+t i)).mpr ⟨i,rfl⟩).1⟩
  · rintro ⟨h1,h2⟩ n
    by_cases hn0 : n = 0
    · subst n
      refine ⟨0,fun _ _ ht => (span_zero ht).le,?_⟩
      intro B
      obtain ⟨p,hp,hprime⟩ := Nat.exists_infinite_primes (B+2)
      obtain ⟨m,t,hz,ht,hs,hq⟩ := fill_offsets (n := 0) (M := 0) (p := p)
        (t := fun _ : Fin 1 => 0) (by omega) (offsets_singleton 0) rfl rfl (by simpa)
      exact ⟨p,m,t,by omega,hz,ht,hs,hq⟩
    by_cases hn1 : n = 1
    · subst n
      refine ⟨2,fun _ _ ht => span_twins ht,?_⟩
      intro B
      obtain ⟨p,hp,hp1,hp2⟩ := h1 (max B 3)
      obtain ⟨ht,hz,hs⟩ := pairOffsets_code
      have hprime (i : Fin 2) : (p+pairOffsets i).Prime := by
        fin_cases i
        · exact hp1
        · exact hp2
      obtain ⟨m,t,htz,htt,hts,hq⟩ := fill_offsets (by omega) ht hz hs hprime
      exact ⟨p,m,t,by omega,htz,htt,hts,hq⟩
    obtain ⟨M,hM⟩ := maximum_exists n
    refine ⟨M,fun m t ht => hM.2 ⟨m,t,ht,rfl⟩,?_⟩
    intro B
    obtain ⟨p,m,t,hp,hz,ht,hs,hpr⟩ := h2 n (by omega) M hM (max B (M+1))
    obtain ⟨l,u,huz,hu,hus,hq⟩ := fill_offsets (by omega) ht hz hs hpr
    exact ⟨p,l,u,by omega,huz,hu,hus,hq⟩

theorem exact_statement_iff : (type_of% @OMA.S_oeis_a399292.main) ↔ H1 ∧ H2 := by
  change original ↔ H1 ∧ H2
  exact exact_residual

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a399292.main := by
  change H1 → H2 → original
  exact fun h1 h2 => exact_residual.mpr ⟨h1,h2⟩

end OMA.R_oeis_a399292_R1
