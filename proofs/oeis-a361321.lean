import OMAStatements.S_oeis_a361321

open OMA.S_oeis_a361321
namespace A361
abbrev C (b c : ℕ) (l : List ℕ) : Set ℕ :=
  {m | P m ∧ m ∉ b :: c :: l ∧ 1 < m.gcd b ∧ m.Coprime c ∧ ¬ m ∣ b}
lemma gcdgt {p x y : ℕ} (hp : 1 < p) (hx : 0 < x) (h₁ : p ∣ x) (h₂ : p ∣ y) : 1 < x.gcd y := lt_of_lt_of_le hp (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hx) (Nat.dvd_gcd h₁ h₂))
lemma boundList {q : ℕ} {l : List ℕ} (h : q ∈ l) : q ≤ l.sum := by
  induction l with
  | nil => simp at h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with rfl | h
    · simp
    · have := ih h
      simp only [List.sum_cons]
      omega
lemma cNonempty {b c : ℕ} (l : List ℕ) (bs : Squarefree b) (cn : c ≠ 0) (nd : ¬ b ∣ c) : (C b c l).Nonempty := by
  obtain ⟨p,hp,hpb,hpc⟩ : ∃ p, p.Prime ∧ p ∣ b ∧ ¬ p ∣ c := by
    by_contra! h
    apply nd
    rw [← Nat.prod_primeFactors_of_squarefree bs]
    apply (Nat.prod_primeFactors_dvd_iff cn).2
    intro p hp
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp, h p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp), cn⟩
  obtain ⟨q,hq,hqp⟩ := Nat.exists_infinite_primes ((b :: c :: l).sum + 1)
  have hbq : b < q := by simp only [List.sum_cons] at hq; omega
  have hcq : c < q := by simp only [List.sum_cons] at hq; omega
  have hpq := (Nat.le_of_dvd bs.ne_zero.bot_lt hpb).trans_lt hbq
  have hqnd (x : ℕ) (hx : x ≠ 0) (hxq : x < q) : ¬ q ∣ x := fun hd => hxq.not_ge (Nat.le_of_dvd hx.bot_lt hd)
  have d : q ∣ p*q := dvd_mul_left _ _
  refine ⟨p*q, ⟨(Nat.squarefree_mul ((Nat.coprime_primes hp hqp).mpr hpq.ne)).mpr ⟨hp.squarefree,hqp.squarefree⟩, Nat.not_prime_mul hp.ne_one hqp.ne_one⟩, ?_, gcdgt hp.one_lt (Nat.mul_pos hp.pos hqp.pos) (dvd_mul_right _ _) hpb, (hp.coprime_iff_not_dvd.mpr hpc).mul_left (hqp.coprime_iff_not_dvd.mpr (hqnd c cn hcq)), fun h => hqnd b bs.ne_zero hbq (d.trans h)⟩
  intro h
  have := boundList h
  have := Nat.le_of_dvd (Nat.mul_pos hp.pos hqp.pos) d
  omega
lemma stepOf {n b c : ℕ} {l : List ℕ} (h : build (n+2) = b :: c :: l) :
    build (n+3) = sInf (C b c l) :: build (n+2) := by
  conv_lhs => rw [build,h]
  rw [h]
lemma shape (n : ℕ) : ∃ l, build (n+2) = a (n+2) :: a (n+1) :: l := by
  induction n with
  | zero => exact ⟨[],rfl⟩
  | succ n ih =>
    obtain ⟨l,h⟩ := ih
    have step := stepOf h
    have he : a (n+3) = sInf (C (a (n+2)) (a (n+1)) l) := by simp [a,step]
    exact ⟨a (n+1) :: l, by rw [show n+1+2 = n+3 from rfl, he, step, h]⟩
lemma headStep (n : ℕ) : build (n+2) = a (n+2) :: build (n+1) := by
  cases n with
  | zero => rfl
  | succ n =>
    obtain ⟨l,h⟩ := shape n
    have step := stepOf h
    have he : a (n+3) = sInf (C (a (n+2)) (a (n+1)) l) := by simp [a,step]
    exact step.trans (congrArg (fun x => x :: build (n+2)) he.symm)
lemma memBuild (n m : ℕ) : m ∈ build (n+1) ↔ ∃ j ≤ n, a (j+1) = m := by
  induction n with
  | zero => simp [build,a,eq_comm]
  | succ n ih =>
    rw [show n+1+1 = n+2 from rfl, headStep, List.mem_cons, ih]
    constructor
    · rintro (h | ⟨j,hj,he⟩)
      · exact ⟨n+1,le_rfl,h.symm⟩
      · exact ⟨j,by omega,he⟩
    · rintro ⟨j,hj,he⟩
      by_cases e : j = n+1
      · subst j; exact Or.inl he.symm
      · exact Or.inr ⟨j,by omega,he⟩
lemma pOne : P 1 := ⟨squarefree_one, by norm_num⟩
lemma pSix : P 6 := by
  refine ⟨Nat.squarefree_iff_prime_squarefree.mpr ?_, by norm_num⟩
  intro p hp hd
  have h := Nat.le_of_dvd (by norm_num : 0 < 6) hd
  have hp2 := hp.two_le
  have e : p = 2 := by nlinarith
  simp [e] at hd
lemma stepChosen (n : ℕ) {l : List ℕ} (h : build (n+2) = a (n+2) :: a (n+1) :: l)
    (bs : Squarefree (a (n+2))) (cn : a (n+1) ≠ 0) (nd : ¬ a (n+2) ∣ a (n+1)) :
    a (n+3) ∈ C (a (n+2)) (a (n+1)) l ∧ ∀ m ∈ C (a (n+2)) (a (n+1)) l, a (n+3) ≤ m := by
  have he : a (n+3) = sInf (C (a (n+2)) (a (n+1)) l) := by simp [a,stepOf h]
  rw [he]
  exact ⟨Nat.sInf_mem (cNonempty l bs cn nd), fun _ => Nat.sInf_le⟩
lemma invariants (n : ℕ) : P (a (n+1)) ∧ P (a (n+2)) ∧ ¬ a (n+2) ∣ a (n+1) := by
  induction n with
  | zero => exact ⟨pOne,pSix,by change ¬ 6 ∣ 1; decide⟩
  | succ n ih =>
    obtain ⟨l,h⟩ := shape n
    have H := (stepChosen n h ih.2.1.1 ih.1.1.ne_zero ih.2.2).1
    exact ⟨ih.2.1,H.1,H.2.2.2.2⟩
lemma greedy (n : ℕ) :
    a (n+3) ∉ build (n+2) ∧ 1 < (a (n+3)).gcd (a (n+2)) ∧ (a (n+3)).Coprime (a (n+1)) ∧ ¬ a (n+3) ∣ a (n+2) ∧
    ∀ m, P m → m ∉ build (n+2) → 1 < m.gcd (a (n+2)) → m.Coprime (a (n+1)) → ¬ m ∣ a (n+2) → a (n+3) ≤ m := by
  obtain ⟨l,h⟩ := shape n
  obtain ⟨hc,hb,hd⟩ := invariants n
  obtain ⟨H,M⟩ := stepChosen n h hb.1 hc.1.ne_zero hd
  rw [h]
  exact ⟨H.2.1,H.2.2.1,H.2.2.2.1,H.2.2.2.2,fun m hm hmem hg hcop hdiv => M m ⟨hm,hmem,hg,hcop,hdiv⟩⟩

abbrev Rules (v : ℕ → ℕ) := ∀ {k}, 2 ≤ k → 1 < (v k).gcd (v (k-1)) ∧ (v k).Coprime (v (k-2)) ∧ ¬ v k ∣ v (k-1)
abbrev History (v : ℕ → ℕ) := ∀ {k b : ℕ}, Squarefree b → ¬b.Prime → b < v k → 1 < b.gcd (v (k-1)) → b.Coprime (v (k-2)) → ¬ b ∣ v (k-1) → ∃ j < k, v j = b
abbrev Debuts (v : ℕ → ℕ) := ∀ N : ℕ, ∃ k > N, 2 ≤ k ∧ ∃ b Q : ℕ, b.Prime ∧ Q.Prime ∧ N < Q ∧ v k = b*Q ∧ b ∣ v (k-1) ∧ ∀ j < k, ¬ Q ∣ v j
lemma debutCore {v : ℕ → ℕ} (sf : ∀ k, Squarefree (v k)) (cut : ∀ b, ∃ N, ∀ k ≥ N, b < v k) (rule : Rules v) (hist : History v) : Debuts v := by
  classical
  intro N
  let B := max N ((Finset.range (N+3)).sup v)
  let P := (Finset.range (B+1)).erase 0
  obtain ⟨i,hi⟩ := cut (P.prod id)
  have hq : ∃ Q ∈ (v i).primeFactors, B < Q := by
    by_contra! hh
    have sub : (v i).primeFactors ⊆ P := fun q h => Finset.mem_erase.mpr ⟨(Nat.prime_of_mem_primeFactors h).ne_zero,Finset.mem_range.mpr (Nat.lt_succ_of_le (hh q h))⟩
    have D := Finset.prod_dvd_prod_of_subset _ _ id sub
    change (∏ p ∈ (v i).primeFactors, p) ∣ P.prod id at D
    rw [Nat.prod_primeFactors_of_squarefree (sf i)] at D
    exact (hi i le_rfl).not_ge (Nat.le_of_dvd (Finset.prod_pos (fun j hj => Nat.pos_of_ne_zero (Finset.mem_erase.mp hj).1)) D)
  obtain ⟨Q,hQ,hBQ⟩ := hq
  have hp := Nat.prime_of_mem_primeFactors hQ
  have hex : ∃ j, Q ∣ v j := ⟨i,Nat.dvd_of_mem_primeFactors hQ⟩
  let k := Nat.find hex
  have hd : Q ∣ v k := Nat.find_spec hex
  have fresh : ∀ j < k, ¬ Q ∣ v j := fun j hj => Nat.find_min hex hj
  have hk : N+3 ≤ k := by
    by_contra! H
    have H' := Finset.le_sup (f := v) (Finset.mem_range.mpr H)
    have H'' := Nat.le_of_dvd (sf k).ne_zero.bot_lt hd
    dsimp [B] at hBQ
    omega
  obtain ⟨hg,hc,_⟩ := rule (k := k) (by omega)
  obtain ⟨b,hb,hbg⟩ := Nat.exists_prime_and_dvd (by omega : (v k).gcd (v (k-1)) ≠ 1)
  have hb₁ := hbg.trans (Nat.gcd_dvd_left _ _)
  have hb₂ := hbg.trans (Nat.gcd_dvd_right _ _)
  have hQold := fresh (k-1) (by omega)
  have hcop := (Nat.coprime_primes hb hp).mpr (fun e => hQold (e ▸ hb₂))
  have d := hcop.mul_dvd_of_dvd_of_dvd hb₁ hd
  refine ⟨k,by omega,by omega,b,Q,hb,hp,lt_of_le_of_lt (le_max_left ..) hBQ, ?_,hb₂,fresh⟩
  apply le_antisymm _ (Nat.le_of_dvd (sf k).ne_zero.bot_lt d)
  by_contra! h
  have ov := Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (Nat.mul_pos hb.pos hp.pos)) (Nat.dvd_gcd (dvd_mul_right b Q) hb₂)
  obtain ⟨j,hj,he⟩ := hist ((sf k).squarefree_of_dvd d) (Nat.not_prime_mul hb.ne_one hp.ne_one) h (lt_of_lt_of_le hb.one_lt ov) (hc.coprime_dvd_left d) (fun h => hQold ((dvd_mul_left Q b).trans h))
  exact fresh j hj (he ▸ dvd_mul_left Q b)
lemma recur {v : ℕ → ℕ} (sf : ∀ k, Squarefree (v k)) (np : ∀ k, ¬ (v k).Prime) (rule : Rules v) (hist : History v) (birth : Debuts v) (cut : ∀ b, ∃ N, ∀ k ≥ N, b < v k) (p : ℕ) (hp : p.Prime) (L : ℕ) : ∃ i ≥ L, p ∣ v i := by
  by_contra! missing
  let D := (Finset.range L).sup v
  obtain ⟨x,hx,hxp⟩ := Nat.exists_infinite_primes (D+p+1)
  obtain ⟨y,hy,hyp⟩ := Nat.exists_infinite_primes (x+1)
  obtain ⟨M,hM⟩ := cut (p*p*y)
  obtain ⟨k,hk,hk2,b,Q,hb,hQ,hQbig,he,hbA,hfresh⟩ := birth (L+M+y+3)
  let W := v (k+1)
  have hW := rule (k := k+1) (by omega)
  simp only [Nat.add_sub_cancel] at hW
  have hcW : W.Coprime (v (k-1)) := by convert hW.2.1 using 2 <;> omega
  have hbg : ¬ b ∣ W := hb.coprime_iff_not_dvd.mp (hcW.symm.coprime_dvd_left hbA)
  obtain ⟨d,hd,hdg⟩ := Nat.exists_prime_and_dvd (ne_of_gt (show 1 < W.gcd (v k) from hW.1))
  have hdb : d ∣ b*Q := he ▸ hdg.trans (Nat.gcd_dvd_right _ _)
  have hdQ : d = Q := ((Nat.dvd_prime hQ).mp ((hd.dvd_mul.mp hdb).resolve_left (fun h => hbg ((((Nat.dvd_prime hb).mp h).resolve_left hd.ne_one) ▸ hdg.trans (Nat.gcd_dvd_left _ _))))).resolve_left hd.ne_one
  have hQW : Q ∣ W := hdQ ▸ hdg.trans (Nat.gcd_dvd_left _ _)
  have hpQ := (Nat.coprime_primes hQ hp).mpr (by omega)
  have hpold := missing k (by omega)
  have hQold := hfresh (k-1) (by omega)
  have hc := (hQ.coprime_iff_not_dvd.mpr hQold).mul_left (hp.coprime_iff_not_dvd.mpr (missing (k-1) (by omega)))
  have hbound : W ≤ Q*p := by
    by_contra! big
    have h1 : Q ∣ v k := he ▸ dvd_mul_left Q b
    obtain ⟨j,hj,hh⟩ := hist (k := k+1) ((Nat.squarefree_mul hpQ).mpr ⟨hQ.squarefree,hp.squarefree⟩) (Nat.not_prime_mul hQ.ne_one hp.ne_one) big (by simpa using gcdgt hQ.one_lt (Nat.mul_pos hQ.pos hp.pos) (dvd_mul_right Q p) h1) (by convert hc using 2 <;> omega) (by simpa using (fun hh => hpold ((dvd_mul_left p Q).trans hh) : ¬Q*p ∣ v k))
    by_cases hjk : j = k
    · subst j; exact hpold (hh ▸ dvd_mul_left p Q)
    · exact hfresh j (by omega) (hh ▸ dvd_mul_right Q p)
  obtain ⟨s,hs⟩ := hQW
  have hsp : s ≤ p := Nat.le_of_mul_le_mul_left (hs ▸ hbound) hQ.pos
  have hs1 : s ≠ 1 := by rintro rfl; exact np (k+1) (by simpa [W] using (show W.Prime from hs ▸ (by simpa using hQ)))
  obtain ⟨r,hr,hrs⟩ := Nat.exists_prime_and_dvd hs1
  have hspos : 0 < s := Nat.pos_of_ne_zero (fun h => (sf (k+1)).ne_zero (by simpa [h,W] using hs))
  have hrp := (Nat.le_of_dvd hspos hrs).trans hsp
  have hrW : r ∣ W := hs ▸ hrs.trans (dvd_mul_left s Q)
  have hrpb : r ≠ p := fun e => missing (k+1) (by omega) (e ▸ hrW)
  have hrb : r ≠ b := fun e => hbg (e ▸ hrW)
  have hpb : p ≠ b := fun e => hpold (e ▸ he ▸ dvd_mul_right b Q)
  obtain ⟨z,hz,hzD,hzp,hzy,hzb⟩ : ∃ z : ℕ, z.Prime ∧ D < z ∧ p < z ∧ z ≤ y ∧ z ≠ b := by
    by_cases h : x = b
    · exact ⟨y,hyp,by omega,by omega,le_rfl,by omega⟩
    · exact ⟨x,hxp,by omega,by omega,by omega,h⟩
  have zr := (Nat.coprime_primes hr hz).mpr (by omega)
  have zp := (Nat.coprime_primes hp hz).mpr (by omega)
  have rp := (Nat.coprime_primes hr hp).mpr hrpb
  have sfz := (Nat.squarefree_mul (zr.mul_left zp)).mpr ⟨(Nat.squarefree_mul rp).mpr ⟨hr.squarefree,hp.squarefree⟩,hz.squarefree⟩
  have hpc : (r*p*z).Coprime (v k) := by
    rw [he]; simp only [Nat.coprime_mul_iff_left,Nat.coprime_mul_iff_right, Nat.coprime_primes hr hb, Nat.coprime_primes hp hb, Nat.coprime_primes hz hb,Nat.coprime_primes hr hQ,Nat.coprime_primes hp hQ,Nat.coprime_primes hz hQ]; omega
  have pd : p ∣ r*p*z := (dvd_mul_left p r).trans (dvd_mul_right _ _)
  have rd : r ∣ r*p*z := (dvd_mul_right r p).trans (dvd_mul_right _ _)
  obtain ⟨j,hj,eq⟩ := hist (k := k+2) sfz (Nat.not_prime_mul (by have := hr.two_le; have := hp.two_le; nlinarith) hz.ne_one) (lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul_right p hrp) hzy) (hM _ (by omega))) (by simpa [W] using gcdgt hr.one_lt sfz.ne_zero.bot_lt rd hrW) (by simpa using hpc) (by simpa [W] using (fun h => missing (k+1) (by omega) (pd.trans h) : ¬r*p*z ∣ W))
  by_cases hjL : L ≤ j
  · exact missing j hjL (eq ▸ pd)
  · have := Finset.le_sup (f := v) (Finset.mem_range.mpr (by omega : j < L)); change v j ≤ D at this
    have hzle := Nat.le_of_dvd sfz.ne_zero.bot_lt (dvd_mul_left z (r*p)); omega

abbrev Starts (E : ℕ → Prop) (N i : ℕ) := N ≤ i ∧ E i ∧ ¬E (i+1)
def Counting := ∀ {E F : ℕ → Prop} {N : ℕ}, E N → (∀ j ≥ N, E j → ¬E (j+1) → F (j+1)) → (∀ j ≥ N, F j → E (j+2)) → (∃ f g : ℕ → ℕ, Set.InjOn f {i | Starts E N i} ∧ Set.InjOn g {i | Starts E N i} ∧ (∀ i j, Starts E N i → Starts E N j → f i ≠ g j) ∧ ∀ i, Starts E N i → f i < i+1 ∧ g i < i+1 ∧ ¬E (f i) ∧ ¬F (f i) ∧ ¬E (g i) ∧ ¬F (g i)) → ∃ B, ∀ i ≥ B, E i
lemma countEpisodes : Counting := by
  classical
  intro E F N hN hstart hlag shadow
  obtain ⟨f,g,hf,hg,hfg,hh⟩ := shadow
  let S := Starts E N
  have classify : ∀ j ≥ N, E j ∨ (∃ i, S i ∧ j = i+1) ∨ (∃ i, S i ∧ j = i+2) := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => exact Or.inl hN
    | succ k hk ih =>
      by_cases he : E (k+1)
      · exact Or.inl he
      rcases ih with h | ⟨i,hi,rfl⟩ | ⟨i,hi,rfl⟩
      · exact Or.inr (Or.inl ⟨k,⟨hk,h,he⟩,rfl⟩)
      · exact Or.inr (Or.inr ⟨i,hi,rfl⟩)
      · exact False.elim (he (hlag (i+1) (by have := hi.1; omega) (hstart i hi.1 hi.2.1 hi.2.2)))
  have bound (t : Finset ℕ) (ht : ∀ i ∈ t, S i) (hdown : ∀ i ∈ t, ∀ j ≤ i, S j → j ∈ t) : t.card ≤ N := by
    have hsub (z : ℕ) (hz : ¬E z) (hz' : ¬F z) (i : ℕ) (hi : i ∈ t) (hzi : z ≤ i) : z ∈ Finset.range N ∪ t.image (·+2) := by
      by_cases h : z < N
      · exact Finset.mem_union_left _ (Finset.mem_range.mpr h)
      rcases classify z (by omega) with he | ⟨j,hj,rfl⟩ | ⟨j,hj,rfl⟩
      · contradiction
      · exact False.elim (hz' (hstart j hj.1 hj.2.1 hj.2.2))
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j,hdown i hi j (by omega) hj,rfl⟩)
    have sub : t.image f ∪ t.image g ⊆ Finset.range N ∪ t.image (·+2) := by
      intro z hz
      rcases Finset.mem_union.mp hz with h | h
      all_goals obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h; obtain ⟨a,b,c,d,e,k⟩ := hh i (ht i hi)
      · exact hsub _ c d i hi (by omega)
      · exact hsub _ e k i hi (by omega)
    have dis : Disjoint (t.image f) (t.image g) := by
      rw [Finset.disjoint_left]
      rintro z ha hb
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨j,hj,hji⟩ := Finset.mem_image.mp hb
      exact hfg i j (ht i hi) (ht j hj) hji.symm
    have H := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
    rw [Finset.card_union_of_disjoint dis, Finset.card_image_of_injOn (hf.mono (fun i hi => ht i hi)), Finset.card_image_of_injOn (hg.mono (fun i hi => ht i hi)), Finset.card_range] at H
    have H' := Finset.card_image_le (s := t) (f := (·+2))
    omega
  have fin : {i | S i}.Finite := by
    by_contra h
    obtain ⟨t,ht,hcard⟩ := Set.Infinite.exists_subset_card_eq h (N+1)
    let T := (Finset.range (t.sup id + 1)).filter S
    have htT : t ⊆ T := fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)), ht hi⟩
    have hb := bound T (fun i hi => (Finset.mem_filter.mp hi).2) (by
      intro i hi j hji hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (lt_of_le_of_lt hji (Finset.mem_range.mp (Finset.mem_filter.mp hi).1)), hj⟩)
    have := Finset.card_le_card htT
    omega
  obtain ⟨b,hb⟩ := fin.bddAbove
  refine ⟨max N (b+3), fun i hi => ?_⟩
  rcases classify i (by omega) with h | ⟨j,hj,rfl⟩ | ⟨j,hj,rfl⟩
  · exact h
  all_goals have := hb hj; omega

lemma overlap {x y : ℕ} (hy : y ≠ 0) (h : ¬ x.Coprime y) : 1 < x.gcd y := by
  have := Nat.gcd_pos_of_pos_right x (Nat.pos_of_ne_zero hy)
  change x.gcd y ≠ 1 at h
  omega
lemma delFactor {u v t a : ℕ} (hu : 1 < u) (hv : 1 < v) (hs : Squarefree ((u*v)*t)) (hc : (u*v).Coprime a) (hg : 1 < ((u*v)*t).gcd a) :
    Squarefree (u*t) ∧ ¬ (u*t).Prime ∧ u*t < (u*v)*t ∧ 1 < (u*t).gcd a ∧ ¬ u*t ∣ a ∧ ¬ (u*v).Coprime (u*t) ∧ ¬ v ∣ u*t := by
  have hc' : v.Coprime (u*t) := Nat.coprime_of_squarefree_mul (by simpa [mul_comm,mul_left_comm,mul_assoc] using hs)
  have hca := Nat.coprime_mul_iff_left.mp hc
  have hgt : 1 < t.gcd a := by simpa [Nat.Coprime.gcd_mul_left_cancel _ hc] using hg
  have ht0 : t ≠ 0 := fun e => hs.ne_zero (by simp [e])
  have ht : 1 < t := lt_of_lt_of_le hgt (Nat.gcd_le_left _ ht0.bot_lt)
  have d : u*t ∣ (u*v)*t := mul_dvd_mul_right (dvd_mul_right _ _) _
  refine ⟨hs.squarefree_of_dvd d, Nat.not_prime_mul (by omega) (by omega), ?_, ?_, ?_, ?_, ?_⟩
  · exact Nat.mul_lt_mul_of_pos_right (by nlinarith [Nat.mul_lt_mul_of_pos_left hv (by omega : 0<u)]) ht0.bot_lt
  · exact lt_of_lt_of_le hgt (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (by positivity)) (Nat.dvd_gcd ((Nat.gcd_dvd_left t a).trans (dvd_mul_left _ _)) (Nat.gcd_dvd_right _ _)))
  · exact fun h => (by have := hca.1.eq_one_of_dvd ((dvd_mul_right u t).trans h); omega)
  · intro h
    have := (Nat.coprime_mul_iff_left.mp h).1.eq_one_of_dvd (dvd_mul_right u t)
    omega
  · intro h
    have := hc'.eq_one_of_dvd h
    omega
lemma shadowOne {v : ℕ → ℕ} (sf : ∀ k, Squarefree (v k)) (rule : Rules v) (hist : History v) {k u z : ℕ} (hk : 2 ≤ k) (hu : 1 < u) (hz : 1 < z) (hc : (u*z).Coprime (v (k-1))) (hd : u*z ∣ v k) : ∃ j < k, v j * z = v k ∧ ¬ (u*z).Coprime (v j) ∧ u ∣ v j ∧ ¬ z ∣ v j := by
  obtain ⟨t,ht⟩ := hd
  have H := delFactor hu hz (ht ▸ sf k) hc (ht ▸ (rule hk).1)
  obtain ⟨j,hj,he⟩ := hist H.1 H.2.1 (ht ▸ H.2.2.1) H.2.2.2.1 ((rule hk).2.1.coprime_dvd_left (by rw [ht]; exact mul_dvd_mul_right (dvd_mul_right u z) t)) H.2.2.2.2.1
  exact ⟨j,hj,by rw [he,ht]; ring,he ▸ H.2.2.2.2.2.1,he ▸ dvd_mul_right _ _, he ▸ H.2.2.2.2.2.2⟩
lemma dichot {v : ℕ → ℕ} (inj : Function.Injective v) (sf : ∀ k, Squarefree (v k)) (rule : Rules v) (hist : History v) (cut : ∀ b, ∃ N, ∀ k ≥ N, b < v k) {m : ℕ} (ms : Squarefree m) (mn : ¬ m.Prime) (m1 : 1 < m) (miss : ∀ i, v i ≠ m) : (∃ B, ∀ i ≥ B, m.Coprime (v i)) ∨ (∃ B, ∀ i ≥ B, ¬ m.Coprime (v i)) := by
  classical
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
  obtain ⟨z,rfl⟩ := hd
  have hz : 1 < z := by by_contra! h; interval_cases z <;> simp_all
  let E := fun j => (p*z).Coprime (v j)
  let F := fun j => p*z ∣ v j
  obtain ⟨K,hK⟩ := cut (p*z)
  by_cases hN : ∃ N ≥ K+2, E N
  · obtain ⟨N,hN,he⟩ := hN
    left
    have st : ∀ j ≥ N, E j → ¬ E (j+1) → F (j+1) := by
      intro j hj he hne
      by_contra h
      obtain ⟨i,hi,hev⟩ := hist (k := j+2) ms mn (hK _ (by omega)) (by simpa using overlap (sf _).ne_zero hne) (by simpa using he) (by simpa [F] using h)
      exact miss i hev
    have lag : ∀ j ≥ N, F j → E (j+2) := by
      intro j hj hd
      exact ((rule (k := j+2) (by omega)).2.1.symm.coprime_dvd_left (by simpa using hd))
    apply countEpisodes he st lag
    have images (u t : ℕ) (e : p*z = u*t) (hu : 1 < u) (ht : 1 < t) : ∃ f : ℕ → ℕ, Set.InjOn f {i | Starts E N i} ∧ ∀ i, Starts E N i → f i < i+1 ∧ ¬ E (f i) ∧ ¬F (f i) ∧ u ∣ v (f i) ∧ ¬t ∣ v (f i) := by
      have H (i : ℕ) (h : Starts E N i) : ∃ j, j < i+1 ∧ v j*t = v (i+1) ∧ ¬E j ∧ u ∣ v j ∧ ¬ t ∣ v j := by
        have A := h.1
        simpa [E,e] using shadowOne sf rule hist (k := i+1) (by omega) hu ht (by simpa [←e] using h.2.1) (by simpa [←e] using st i h.1 h.2.1 h.2.2)
      let f (i : ℕ) := if h : Starts E N i then (H i h).choose else 0
      have prop (i : ℕ) (h : Starts E N i) := (H i h).choose_spec
      refine ⟨f, ?_, ?_⟩
      · intro i hi j hj hfg
        change Starts E N i at hi
        change Starts E N j at hj
        simp only [f,dif_pos hi,dif_pos hj] at hfg
        have eq : v (i+1) = v (j+1) := by rw [←(prop i hi).2.1,←(prop j hj).2.1]; exact congrArg (fun l => v l*t) hfg
        exact Nat.succ.inj (inj eq)
      · intro i h
        obtain ⟨a,b,c,d,k⟩ := prop i h
        simp only [f, dif_pos h]
        exact ⟨a,c,fun hh => k ((dvd_mul_left t u).trans (e ▸ hh)),d,k⟩
    obtain ⟨f,hf,H⟩ := images p z rfl hp.one_lt hz
    obtain ⟨g,hg,G⟩ := images z p (mul_comm ..) hz hp.one_lt
    exact ⟨f,g,hf,hg,fun i j hi hj heq => (G j hj).2.2.2.2 (heq ▸ (H i hi).2.2.2.1),fun i hi => ⟨(H i hi).1,(G i hi).1,(H i hi).2.1,(H i hi).2.2.1,(G i hi).2.1,(G i hi).2.2.1⟩⟩
  · exact Or.inr ⟨K+2,fun i hi h => hN ⟨i,hi,h⟩⟩

abbrev Cover (v : ℕ → ℕ) (m : ℕ) := ∃ N, ∀ i ≥ N, ¬ m.Coprime (v i)
lemma finish {v : ℕ → ℕ} (birth : Debuts v) (recurs : ∀ p : ℕ, p.Prime → ∀ L, ∃ i ≥ L, p ∣ v i) (split : ∀ m : ℕ, Squarefree m → ¬m.Prime → 1 < m → (∀ i, v i ≠ m) → (∃ B, ∀ i ≥ B, m.Coprime (v i)) ∨ Cover v m) (m : ℕ) (ms : Squarefree m) (mn : ¬ m.Prime) (m1 : 1 < m) : ∃ i, v i = m := by
  have force (m : ℕ) (ms : Squarefree m) (mn : ¬m.Prime) (hm : 1 < m) (miss : ∀ i, v i ≠ m) : Cover v m := by
    apply (split m ms mn hm miss).resolve_left
    rintro ⟨L,hL⟩
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
    obtain ⟨i,hi,hp'⟩ := recurs p hp L
    exact (hp.coprime_iff_not_dvd.mp ((hL i hi).coprime_dvd_left hd)) hp'
  by_contra! miss
  obtain ⟨L,hL⟩ := force m ms mn m1 miss
  let D := (Finset.range L).sup v
  obtain ⟨x,hx,hxp⟩ := Nat.exists_infinite_primes (D+m+1)
  obtain ⟨y,hy,hyp⟩ := Nat.exists_infinite_primes (x+1)
  have xy := (Nat.coprime_primes hxp hyp).mpr (by omega)
  have cop (p : ℕ) (hp : p.Prime) (hh : m < p) := (hp.coprime_iff_not_dvd.mpr (fun hd => hh.not_ge (Nat.le_of_dvd ms.ne_zero.bot_lt hd))).symm
  have cc := (cop x hxp (by omega)).mul_right (cop y hyp (by omega))
  have sx := (Nat.squarefree_mul xy).mpr ⟨hxp.squarefree,hyp.squarefree⟩
  obtain ⟨T,hT⟩ := force (x*y) sx (Nat.not_prime_mul hxp.ne_one hyp.ne_one) (by have := hxp.two_le; have := hyp.two_le; nlinarith) (by
    intro i he
    by_cases h : L ≤ i
    · exact hL i h (he ▸ cc)
    · have hv : v i ≤ D := Finset.le_sup (f := v) (Finset.mem_range.mpr (by omega))
      have h' := Nat.le_of_dvd sx.ne_zero.bot_lt (dvd_mul_right x y); omega)
  obtain ⟨i,hi,_,b,Q,hb,hQ,hq,he,_,_⟩ := birth (L+T+m+x*y)
  have div (d : ℕ) (hd : d ≠ 0) (hdQ : d < Q) (h : ¬d.Coprime (v i)) : b ∣ d := by
    by_contra hd'
    exact h (he ▸ (hb.coprime_iff_not_dvd.mpr hd').symm.mul_right (hQ.coprime_iff_not_dvd.mpr (fun e => hdQ.not_ge (Nat.le_of_dvd hd.bot_lt e))).symm)
  exact (hb.coprime_iff_not_dvd.mp (cc.coprime_dvd_left (div m ms.ne_zero (by omega) (hL _ (by omega))))) (div (x*y) sx.ne_zero (by omega) (hT _ (by omega)))
end A361
open A361

theorem OMA.solution : type_of% @OMA.S_oeis_a361321.main := by
  let v (k : ℕ) := a (k+1)
  have early : ∀ j k, j < k → v j ≠ v k := by
    intro j k hj he
    cases k with
    | zero => omega
    | succ k =>
      cases k with
      | zero =>
        have : j = 0 := by omega
        subst j
        change 1 = 6 at he
        omega
      | succ n =>
        exact (greedy n).1 ((memBuild (n+1) _).2 ⟨j,by omega,he⟩)
  have inj : Function.Injective v := by
    intro i j he
    rcases lt_trichotomy i j with h | h | h
    · exact (early i j h he).elim
    · exact h
    · exact (early j i h he.symm).elim
  have sf (i : ℕ) : Squarefree (v i) := (invariants i).1.1
  have np (i : ℕ) : ¬(v i).Prime := (invariants i).1.2
  have cut (b : ℕ) : ∃ N, ∀ k ≥ N, b < v k := Filter.eventually_atTop.1 (inj.nat_tendsto_atTop.eventually_gt_atTop b)
  have rule : Rules v := by
    intro k hk
    cases k with
    | zero => omega
    | succ k =>
      cases k with
      | zero => omega
      | succ n =>
        have g := (greedy n).2
        exact ⟨g.1,g.2.1,g.2.2.1⟩
  have hist : History v := by
    intro k b hs hn hb hg hc hd
    cases k with
    | zero =>
      have h : 1 < b.gcd 1 := hg
      simp at h
    | succ k =>
      cases k with
      | zero =>
        have h : 1 < b.gcd 1 := hg
        simp at h
      | succ n =>
        by_contra! none
        exact hb.not_ge ((greedy n).2.2.2.2 b ⟨hs,hn⟩ (by
          intro h
          obtain ⟨j,hj,he⟩ := (memBuild (n+1) b).1 h
          exact none j (by omega) he) hg hc hd)
  have birth : Debuts v := debutCore sf cut rule hist
  refine ⟨?_,?_,?_⟩
  · intro i hi
    have hi' : 1 ≤ i := hi
    have e : i - 1 + 1 = i := by omega
    change P (a i)
    simpa only [e] using (invariants (i-1)).1
  · intro i hi j hj he
    have hi' : 1 ≤ i := hi
    have hj' : 1 ≤ j := hj
    have ei : i - 1 + 1 = i := by omega
    have ej : j - 1 + 1 = j := by omega
    have hvi : v (i-1) = v (j-1) := by simpa only [v,ei,ej] using he
    have := inj hvi
    omega
  · intro m hm
    change P m at hm
    by_cases h : m = 1
    · subst m
      exact ⟨1,by change (1 : ℕ) ≤ 1; exact le_rfl,rfl⟩
    have hm1 : 1 < m := by have := hm.1.ne_zero; omega
    obtain ⟨i,hi⟩ := finish birth (recur sf np rule hist birth cut) (fun _ => dichot inj sf rule hist cut) m hm.1 hm.2 hm1
    exact ⟨i+1,by change 1 ≤ i+1; omega,hi⟩