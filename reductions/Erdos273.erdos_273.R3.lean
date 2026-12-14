import FormalConjectures.ErdosProblems.«273»

-- Reduction Erdos273.erdos_273.R3 of Erdős Problem 273
-- Credit: @Ethant35
/-!
Two disjoint quotient covers, for arbitrary choices of the two progressions.
The first uses period 420 and the second 2160. A residue of modulus e in
either template can be split into k subclasses. Each subclass may take
any unused prime p with p - 1 dividing the product of the stride, e and k.
H1 is the finite allocation lemma with multiplicities. H2 asks for a
partial cover and counts of available primes p with prescribed divisibility of p - 1.
No residues on the reserve primes are required.
For example at stride 12, the e = 20 slot can use the single prime 241,
or split into five slots for 101, 151, 401, 601, 1201. Each p - 1 divides 1200.
The separate theorem overlap_three records a consequence for the parity method.
-/

open Pointwise

namespace OMA.R_Erdos273_erdos_273_R3

/-- A finite Hall lemma for assigning k distinct representatives per label. -/
def H1 : Prop :=
  ∀ (s : Finset ℕ) (k : ℕ → ℕ) (B : ℕ → Finset ℕ),
    (∀ u : Finset ℕ, u ⊆ s → (∑ q ∈ u, k q) ≤ (u.biUnion B).card) →
    ∃ g : ((q : ↥s) × Fin (k q.val)) → ℕ, Function.Injective g ∧
      ∀ i, g i ∈ B i.1.val

/-- Cover outside two progressions, leaving a supply of unused labels.
Each cut tests only divisibility, primality and cardinality. -/
def H2 : Prop :=
  let A : Finset ℕ := {11, 17, 29, 31, 41, 43, 61, 71, 127, 181, 211, 241, 281, 337, 421, 631}
  let B : Finset ℕ := {19, 37, 73, 97, 109, 163, 193, 433, 541, 577, 811, 1297, 1621, 2161, 6481}
  let e (q : ℕ) := (q-1) / Nat.gcd 12 (q-1)
  ∃ (M N u v : ℕ) (P : Finset ℕ) (a k : ℕ → ℕ),
    0 < M ∧ 0 < N ∧ (∀ p ∈ P, Nat.Prime p ∧ 5 ≤ p) ∧
    (∀ n : ℕ, n % M = u ∨ n % N = v ∨ ∃ p ∈ P, n ≡ a p [MOD p-1]) ∧
    (∀ q ∈ A ∪ B, 0 < k q) ∧
    ∀ U : Finset ℕ, U ⊆ A ∪ B →
      (∑ q ∈ U, k q) ≤ (U.biUnion fun q =>
        (((if q ∈ A then M else N) * (e q * k q)).divisors.image Nat.succ).filter
          fun p => p ∉ P ∧ Nat.Prime p ∧ 5 ≤ p).card

private lemma certified (S : Finset ℕ) (L : ℕ) (R : List (ℕ × ℕ × ℕ))
    (pos : 0 < L)
    (valid : ∀ z ∈ R, z.1 ∈ S ∧ z.2.1 ∣ L ∧
      z.2.1 = (z.1-1) / Nat.gcd 12 (z.1-1) ∧
      ((R.find? fun w => w.1 == z.1).getD (0,0,0)).2.2 = z.2.2)
    (cov : ∀ t < L, (R.any fun z => t % z.2.1 == z.2.2) = true) :
    ∃ b : ℕ → ℕ, ∀ t : ℕ, ∃ q ∈ S, t % ((q-1) / Nat.gcd 12 (q-1)) = b q := by
  refine ⟨fun q => ((R.find? fun w => w.1 == q).getD (0,0,0)).2.2, ?_⟩
  intro t
  obtain ⟨z,hz,ht⟩ := List.any_eq_true.mp
    (cov (t % L) (Nat.mod_lt t pos))
  obtain ⟨hs,hd,he,hr⟩ := valid z hz
  refine ⟨z.1, hs, ?_⟩
  have eq := beq_iff_eq.mp ht
  rw [Nat.mod_mod_of_dvd t hd] at eq
  rw [← he]
  exact eq.trans hr.symm

set_option maxRecDepth 6000 in
set_option maxHeartbeats 8000000 in
theorem two_templates :
    let A : Finset ℕ := {11, 17, 29, 31, 41, 43, 61, 71, 127, 181, 211, 241, 281, 337, 421, 631}
    let B : Finset ℕ := {19, 37, 73, 97, 109, 163, 193, 433, 541, 577, 811, 1297, 1621, 2161, 6481}
    let e (q : ℕ) := (q-1) / Nat.gcd 12 (q-1)
    Disjoint A B ∧ ∃ b : ℕ → ℕ, ∀ t : ℕ,
      (∃ q ∈ A, t % e q = b q) ∧ (∃ q ∈ B, t % e q = b q) := by
  intro A B e
  have dis : Disjoint A B := by decide +kernel
  let RA : List (ℕ × ℕ × ℕ) := [
    (11, 5, 3), (17, 4, 1), (29, 7, 5), (31, 5, 4),
    (41, 10, 6), (43, 7, 6), (61, 5, 0), (71, 35, 17),
    (127, 21, 15), (181, 15, 7), (211, 35, 7), (241, 20, 11),
    (281, 70, 32), (337, 28, 11), (421, 35, 2), (631, 105, 92)]
  have ha := certified A 420 RA (by decide) (by decide +kernel) (by
      intro t ht
      have checked : (List.range 420).all (fun t => RA.any
        fun z => t % z.2.1 == z.2.2) = true := by rfl
      exact List.all_eq_true.mp checked _ (List.mem_range.mpr ht))
  let RB : List (ℕ × ℕ × ℕ) := [
    (19, 3, 1), (37, 3, 0), (73, 6, 2), (97, 8, 1),
    (109, 9, 5), (163, 27, 11), (193, 16, 5), (433, 36, 35),
    (541, 45, 2), (577, 48, 29), (811, 135, 128), (1297, 108, 83),
    (1621, 135, 20), (2161, 180, 119), (6481, 540, 371)]
  have hb := certified B 2160 RB (by decide) (by decide +kernel) (by
      intro t ht
      have h : t / 120 < 18 := by omega
      have checked : (List.range' (t / 120 * 120) 120).all
          (fun t => RB.any fun z => t % z.2.1 == z.2.2) = true := by
        generalize t / 120 = block at h ⊢
        interval_cases block <;> rfl
      exact List.all_eq_true.mp checked _ (List.mem_range'_1.mpr (by omega)))
  obtain ⟨a,ca⟩ := ha
  obtain ⟨b,cb⟩ := hb
  refine ⟨dis, fun q => if q ∈ A then a q else b q, fun t => ⟨?_, ?_⟩⟩
  · obtain ⟨q,hq,ht⟩ := ca t
    exact ⟨q,hq, by simpa only [if_pos hq] using (show t % e q = a q from ht)⟩
  · obtain ⟨q,hq,ht⟩ := cb t
    have hn := fun h : q ∈ A => Finset.disjoint_left.mp dis h hq
    exact ⟨q,hq, by simpa only [if_neg hn] using (show t % e q = b q from ht)⟩

/-- A quotient cover supplies the missing residue 5 mod 6 of a half-cover. -/
private lemma half_of_template (S : Finset ℕ) (b : ℕ → ℕ)
    (hs : ∀ p ∈ S, p ≠ 5 ∧ p ≠ 7 ∧ p ≠ 13 ∧
      (p-1)/2 ∣ 6 * ((p-1) / Nat.gcd 12 (p-1)))
    (hc : ∀ t : ℕ, ∃ p ∈ S, t % ((p-1) / Nat.gcd 12 (p-1)) = b p) :
    ∃ a : ℕ → ℕ, ∀ n : ℕ, ∃ p ∈ ({5,7,13} : Finset ℕ) ∪ S,
      n ≡ a p [MOD (p-1)/2] := by
  let a (p : ℕ) := if p = 5 ∨ p = 7 then 0 else if p = 13 then 1 else 5 + 6 * b p
  refine ⟨a, fun n => ?_⟩
  by_cases h2 : n % 2 = 0
  · exact ⟨5,Finset.mem_union_left _ (by decide), h2⟩
  by_cases h3 : n % 3 = 0
  · exact ⟨7,Finset.mem_union_left _ (by decide), h3⟩
  by_cases h6 : n % 6 = 1
  · exact ⟨13,Finset.mem_union_left _ (by decide), h6⟩
  have eq : n = 5 + 6 * (n / 6) := by omega
  obtain ⟨p,hp,hr⟩ := hc (n/6)
  obtain ⟨h5,h7,h13,hd⟩ := hs p hp
  refine ⟨p, Finset.mem_union_right _ hp, ?_⟩
  have hm : n/6 ≡ b p [MOD (p-1) / Nat.gcd 12 (p-1)] :=
    hr ▸ (Nat.mod_modEq (n/6) ((p-1) / Nat.gcd 12 (p-1))).symm
  have lift := ((hm.mul_left' 6).add_left 5).of_dvd hd
  rw [← eq] at lift
  simpa only [a, h5, h7, h13, or_self, if_false] using lift

/- The two shifted-prime half-covers share exactly three labels.
This improves the seed of Erdos273.erdos_273.R1.H2.R1 from eight to three. -/
set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
theorem overlap_three :
    let C (S : Finset ℕ) := (∀ p ∈ S, Nat.Prime p ∧ 5 ≤ p) ∧
      ∃ a : ℕ → ℕ, ∀ n : ℕ, ∃ p ∈ S, n ≡ a p [MOD (p-1)/2]
    ∃ X Y : Finset ℕ, C X ∧ C Y ∧ X ∩ Y = {5,7,13} := by
  intro C
  let A : Finset ℕ := {11, 17, 29, 31, 41, 43, 61, 71, 127, 181, 211, 241, 281, 337, 421, 631}
  let B : Finset ℕ := {19, 37, 73, 97, 109, 163, 193, 433, 541, 577, 811, 1297, 1621, 2161, 6481}
  obtain ⟨_, b, h⟩ := two_templates
  refine ⟨{5,7,13} ∪ A, {5,7,13} ∪ B, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · intro p hp
    fin_cases hp <;> norm_num
  · exact half_of_template A b (by decide +kernel) (fun t => (h t).1)
  · intro p hp
    fin_cases hp <;> norm_num
  · exact half_of_template B b (by decide +kernel) (fun t => (h t).2)
  · decide +kernel

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/Erdos273.erdos_273.R1.H1.lean#L9-L90 (via LTS Wiki)
private lemma transfer (P : Finset ℕ) (a : ℕ → ℕ)
    (hP : ∀ p ∈ P, Nat.Prime p ∧ 5 ≤ p)
    (hcov : ∀ n : ℕ, ∃ p ∈ P, n % (p-1) = a p % (p-1)) :
    type_of% @Erdos273.erdos_273 := by
  let L : ℕ := P.lcm (fun p => p - 1)
  have hL_pos : 0 < L := by
    have hL_ne : L ≠ 0 := by
      intro h0
      rw [Finset.lcm_eq_zero_iff] at h0
      obtain ⟨p, hp, hp0⟩ := h0
      have := (hP p hp).2
      omega
    omega
  refine ⟨{
    ι := P
    fintypeIndex := inferInstance
    residue := fun i => (a i.1 : ℤ)
    moduli := fun i => Ideal.span {((i.1 - 1 : ℕ) : ℤ)}
    unionCovers := ?_
    ne_bot := ?_
    ne_top := ?_
    injective_moduli := ?_
  }, ?_⟩
  · ext z
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    let r : ℤ := z % (L : ℤ)
    have hr_nonneg : 0 ≤ r := Int.emod_nonneg z (by exact_mod_cast hL_pos.ne')
    let n : ℕ := r.toNat
    have hn_cast : (n : ℤ) = r := Int.toNat_of_nonneg hr_nonneg
    obtain ⟨p, hp, hmod⟩ := hcov n
    refine ⟨⟨p, hp⟩, ?_⟩
    have hdvd_L : p - 1 ∣ L := Finset.dvd_lcm hp
    have hdvd_Lz : ((p - 1 : ℕ) : ℤ) ∣ (L : ℤ) := Int.natCast_dvd_natCast.mpr hdvd_L
    have hz_mod : ((p - 1 : ℕ) : ℤ) ∣ z - (n : ℤ) := by
      have h1 : (L : ℤ) ∣ z - r := by
        refine ⟨z / (L : ℤ), ?_⟩
        have hdiv := Int.mul_ediv_add_emod z (L : ℤ)
        dsimp only [r]
        linarith
      rw [hn_cast]
      exact dvd_trans hdvd_Lz h1
    have hn_mod : ((p - 1 : ℕ) : ℤ) ∣ (n : ℤ) - (a p : ℤ) := by
      have hna : (n : ℤ) % ((p - 1 : ℕ) : ℤ) = (a p : ℤ) % ((p - 1 : ℕ) : ℤ) := by
        exact_mod_cast hmod
      refine ⟨(n : ℤ) / ((p - 1 : ℕ) : ℤ) - (a p : ℤ) / ((p - 1 : ℕ) : ℤ), ?_⟩
      have h1 := Int.mul_ediv_add_emod (n : ℤ) ((p - 1 : ℕ) : ℤ)
      have h2 := Int.mul_ediv_add_emod (a p : ℤ) ((p - 1 : ℕ) : ℤ)
      linarith
    have hzdvd : ((p - 1 : ℕ) : ℤ) ∣ z - (a p : ℤ) := by
      have := dvd_add hz_mod hn_mod
      rwa [show z - (n : ℤ) + ((n : ℤ) - (a p : ℤ)) = z - (a p : ℤ) by ring] at this
    refine Set.mem_add.mpr ⟨(a p : ℤ), Set.mem_singleton _, z - (a p : ℤ), ?_, by ring⟩
    change z - (a p : ℤ) ∈ Ideal.span {((p - 1 : ℕ) : ℤ)}
    exact Ideal.mem_span_singleton.mpr hzdvd
  · intro i hbot
    have hmem : ((i.1 - 1 : ℕ) : ℤ) ∈ (⊥ : Ideal ℤ) := by
      rw [← hbot]
      exact Ideal.subset_span (Set.mem_singleton _)
    rw [Ideal.mem_bot] at hmem
    have h5 := (hP i.1 i.2).2
    omega
  · intro i htop
    have hmem : (1 : ℤ) ∈ Ideal.span {((i.1 - 1 : ℕ) : ℤ)} := by
      rw [htop]
      exact Submodule.mem_top
    rw [Ideal.mem_span_singleton] at hmem
    have hle := Int.le_of_dvd (by decide : (0 : ℤ) < 1) hmem
    have h5 := (hP i.1 i.2).2
    omega
  · intro i j heq
    have hassoc : Associated ((i.1 - 1 : ℕ) : ℤ) ((j.1 - 1 : ℕ) : ℤ) :=
      Ideal.span_singleton_eq_span_singleton.mp heq
    have hnat : ((i.1 - 1 : ℕ) : ℤ).natAbs = ((j.1 - 1 : ℕ) : ℤ).natAbs :=
      Int.associated_iff_natAbs.mp hassoc
    simp only [Int.natAbs_natCast] at hnat
    have hi5 := (hP i.1 i.2).2
    have hj5 := (hP j.1 j.2).2
    exact Subtype.ext (by omega)
  · intro i
    exact ⟨i.1, (hP i.1 i.2).1, (hP i.1 i.2).2, rfl⟩

/-- Splitting a quotient residue into k residue classes and then lifting. -/
private lemma split_lift (n M u e k b d : ℕ) (hu : n % M = u)
    (hr : (n / M) % e = b) (hd : d ∣ M * (e * k)) :
    n ≡ u + M * (b + e * ((n / M / e) % k)) [MOD d] := by
  have h := (((Nat.mod_modEq (n / M / e) k).symm.mul_left' e).add_left b).mul_left' M
  have eq : u + M * (b + e * (n / M / e)) = n := by
    rw [← hu, ← hr, Nat.mod_add_div, Nat.mod_add_div]
  have hl := (h.add_left u).of_dvd hd
  rw [eq] at hl
  exact hl

set_option maxHeartbeats 500000 in
private lemma complete (A B : Finset ℕ)
    (patterns : Disjoint A B ∧ ∃ b : ℕ → ℕ, ∀ t : ℕ,
      (∃ q ∈ A, t % ((q-1) / Nat.gcd 12 (q-1)) = b q) ∧
      (∃ q ∈ B, t % ((q-1) / Nat.gcd 12 (q-1)) = b q)) (hall : H1)
    (partialCover :
     let e (q : ℕ) := (q-1) / Nat.gcd 12 (q-1)
     ∃ (M N u v : ℕ) (P : Finset ℕ) (a k : ℕ → ℕ),
       0 < M ∧ 0 < N ∧ (∀ p ∈ P, Nat.Prime p ∧ 5 ≤ p) ∧
       (∀ n : ℕ, n % M = u ∨ n % N = v ∨ ∃ p ∈ P, n ≡ a p [MOD p-1]) ∧
       (∀ q ∈ A ∪ B, 0 < k q) ∧
       ∀ U : Finset ℕ, U ⊆ A ∪ B →
         (∑ q ∈ U, k q) ≤ (U.biUnion fun q =>
           (((if q ∈ A then M else N) * (e q * k q)).divisors.image Nat.succ).filter
             fun p => p ∉ P ∧ Nat.Prime p ∧ 5 ≤ p).card) :
    type_of% @Erdos273.erdos_273 := by
  classical
  let S := A ∪ B
  let e (q : ℕ) := (q-1) / Nat.gcd 12 (q-1)
  obtain ⟨M,N,u,v,P,a,k,_,_,hP,hcov,hk,hcut⟩ := partialCover
  let stride (q : ℕ) := if q ∈ A then M else N
  let start (q : ℕ) := if q ∈ A then u else v
  let C (q : ℕ) := (((stride q * (e q * k q)).divisors.image Nat.succ).filter
    fun p => p ∉ P ∧ Nat.Prime p ∧ 5 ≤ p)
  obtain ⟨g,inj,hg⟩ := hall S k C hcut
  let I := (q : ↥S) × Fin (k q.val)
  obtain ⟨dis,b,hb⟩ := patterns
  let r (i : I) := start i.1.val + stride i.1.val * (b i.1.val + e i.1.val * i.2.val)
  have spec (i : I) : g i ∉ P ∧ (Nat.Prime (g i) ∧ 5 ≤ g i) ∧
      g i - 1 ∣ stride i.1.val * (e i.1.val * k i.1.val) := by
    obtain ⟨himem,hout,hprime,hge⟩ := Finset.mem_filter.mp (hg i)
    refine ⟨hout,⟨hprime,hge⟩,?_⟩
    obtain ⟨x,hx,hxe⟩ := Finset.mem_image.mp himem
    rw [← hxe, Nat.succ_sub_one]
    exact (Nat.mem_divisors.mp hx).1
  let F := P ∪ Finset.univ.image g
  let a' := Function.extend g r a
  have fill (n q : ℕ) (hq : q ∈ S) (hu : n % stride q = start q)
      (hr : n / stride q % e q = b q) :
      ∃ p ∈ F, n % (p-1) = a' p % (p-1) := by
    let i : I := ⟨⟨q,hq⟩, ⟨(n / stride q / e q) % k q, Nat.mod_lt _ (hk q hq)⟩⟩
    refine ⟨g i, Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)), ?_⟩
    rw [show a' (g i) = r i from inj.extend_apply r a i]
    exact split_lift n (stride q) (start q) (e q) (k q) (b q) (g i-1) hu hr (spec i).2.2
  apply transfer F a'
  · intro p hp
    rcases Finset.mem_union.mp hp with h | h
    · exact hP p h
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
      exact (spec i).2.1
  · intro n
    rcases hcov n with h | h | ⟨p,hp,ha⟩
    · obtain ⟨q,hq,hr⟩ := (hb (n/M)).1
      apply fill n q (Finset.mem_union_left _ hq)
      · simpa only [stride, start, if_pos (show q ∈ A from hq)] using h
      · simpa only [stride, if_pos (show q ∈ A from hq)] using hr
    · obtain ⟨q,hq,hr⟩ := (hb (n/N)).2
      have hn : q ∉ A := fun hq' => Finset.disjoint_left.mp dis hq' hq
      apply fill n q (Finset.mem_union_right _ hq)
      · simpa only [stride, start, if_neg hn] using h
      · simpa only [stride, if_neg hn] using hr
    · have hmiss : ¬ ∃ i, g i = p := by
        rintro ⟨i,rfl⟩
        exact (spec i).1 hp
      refine ⟨p,Finset.mem_union_left _ hp,?_⟩
      simpa only [a', Function.extend, dif_neg hmiss] using (show n % (p-1) = a p % (p-1) from ha)

theorem main : H1 → H2 → type_of% @Erdos273.erdos_273 :=
  complete {11, 17, 29, 31, 41, 43, 61, 71, 127, 181, 211, 241, 281, 337, 421, 631}
    {19, 37, 73, 97, 109, 163, 193, 433, 541, 577, 811, 1297, 1621, 2161, 6481} two_templates

end OMA.R_Erdos273_erdos_273_R3
