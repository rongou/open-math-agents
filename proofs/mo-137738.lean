import OMAStatements.S_mo_137738

namespace OMAPf

open Polynomial

theorem smul_mk' {A : Type*} [CommRing A] (J : Ideal A) (s a : A) :
    s • Ideal.Quotient.mk J a = Ideal.Quotient.mk J (s * a) := by
  rw [← Ideal.Quotient.mk_eq_mk, ← Ideal.Quotient.mk_eq_mk, ← smul_eq_mul,
    Submodule.Quotient.mk_smul]

theorem mem_ass_quot {R : Type*} [CommRing R] [IsNoetherianRing R] (J p : Ideal R) :
    p ∈ associatedPrimes R (R ⧸ J) ↔ p.IsPrime ∧ ∃ x : R, ∀ r, r ∈ p ↔ r * x ∈ J := by
  rw [AssociatedPrimes.mem_iff, isAssociatedPrime_iff]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨x, hx⟩
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    refine ⟨y, fun r => ?_⟩
    rw [hx, Submodule.mem_colon_singleton, Submodule.mem_bot, smul_mk',
      Ideal.Quotient.eq_zero_iff_mem]
  · rintro ⟨y, hy⟩
    refine ⟨Ideal.Quotient.mk J y, ?_⟩
    ext r
    rw [hy, Submodule.mem_colon_singleton, Submodule.mem_bot, smul_mk',
      Ideal.Quotient.eq_zero_iff_mem]

section Main

variable {R : Type*} [CommRing R]

def Aset (I : Ideal R) (n : ℕ) : Set (Ideal R) :=
  {p | p.IsPrime ∧ ∃ x ∈ I ^ n, ∀ r, r ∈ p ↔ r * x ∈ I ^ (n + 1)}

theorem F1 [IsNoetherianRing R] (I : Ideal R) (n : ℕ) :
    Aset I n ⊆ associatedPrimes R (R ⧸ I ^ (n + 1)) := by
  rintro p ⟨hp, x, -, hx⟩
  rw [mem_ass_quot]
  exact ⟨hp, x, hx⟩

theorem F2 [IsNoetherianRing R] (I : Ideal R) (n : ℕ) :
    associatedPrimes R (R ⧸ I ^ (n + 1)) ⊆ Aset I n ∪ associatedPrimes R (R ⧸ I ^ n) := by
  intro p hp
  rw [mem_ass_quot] at hp
  obtain ⟨hpp, x, hx⟩ := hp
  by_cases h : ∃ s, s ∉ p ∧ s * x ∈ I ^ n
  · obtain ⟨s, hs, hsx⟩ := h
    left
    refine ⟨hpp, s * x, hsx, fun r => ?_⟩
    rw [← mul_assoc, ← hx]
    constructor
    · intro hr
      exact Ideal.mul_mem_right s p hr
    · intro hr
      exact (hpp.mem_or_mem hr).resolve_right hs
  · right
    rw [mem_ass_quot]
    refine ⟨hpp, x, fun r => ⟨fun hr => ?_, fun hr => ?_⟩⟩
    · exact Ideal.pow_le_pow_right (Nat.le_succ n) ((hx r).1 hr)
    · by_contra hr'
      exact h ⟨r, hr', hr⟩

theorem helper3 (I : Ideal R) {e y : R} {a b : ℕ}
    (he : ∀ g ∈ I, e * g ∈ I ^ (b + 2)) (hy : y ∈ I ^ (a + 1)) : y * e ∈ I ^ (a + b + 2) := by
  rw [pow_succ] at hy
  refine Submodule.mul_induction_on hy (C := fun y => y * e ∈ I ^ (a + b + 2)) ?_ ?_
  · intro u hu g hg
    rw [mul_assoc, mul_comm g e, show a + b + 2 = a + (b + 2) by omega, pow_add]
    exact Ideal.mul_mem_mul hu (he g hg)
  · intro u v hu hv
    rw [add_mul]
    exact Ideal.add_mem _ hu hv

def Kid (I : Ideal R) : Ideal (reesAlgebra I) where
  carrier := {f | ∀ i, ∀ g ∈ I, (f : R[X]).coeff i * g ∈ I ^ (i + 2)}
  add_mem' := by
    intro a b ha hb i g hg
    rw [Subalgebra.coe_add, Polynomial.coeff_add, add_mul]
    exact Ideal.add_mem _ (ha i g hg) (hb i g hg)
  zero_mem' := by
    intro i g hg
    rw [Subalgebra.coe_zero, Polynomial.coeff_zero, zero_mul]
    exact Ideal.zero_mem _
  smul_mem' := by
    intro c f hf i g hg
    rw [smul_eq_mul, Subalgebra.coe_mul, Polynomial.coeff_mul, Finset.sum_mul]
    refine Ideal.sum_mem _ fun uv huv => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at huv
    have h1 : (c : R[X]).coeff uv.1 ∈ I ^ uv.1 := (mem_reesAlgebra_iff I _).1 c.2 uv.1
    have h2 := Ideal.mul_mem_mul h1 (hf uv.2 g hg)
    rw [← pow_add, show uv.1 + (uv.2 + 2) = i + 2 by omega, ← mul_assoc] at h2
    exact h2

theorem mem_Kid (I : Ideal R) (f : reesAlgebra I) :
    f ∈ Kid I ↔ ∀ i, ∀ g ∈ I, (f : R[X]).coeff i * g ∈ I ^ (i + 2) := Iff.rfl

def Jid (I : Ideal R) : Ideal (reesAlgebra I) where
  carrier := {f | ∀ i, (f : R[X]).coeff i ∈ I ^ (i + 1)}
  add_mem' := by
    intro a b ha hb i
    rw [Subalgebra.coe_add, Polynomial.coeff_add]
    exact Ideal.add_mem _ (ha i) (hb i)
  zero_mem' := by
    intro i
    rw [Subalgebra.coe_zero, Polynomial.coeff_zero]
    exact Ideal.zero_mem _
  smul_mem' := by
    intro c f hf i
    rw [smul_eq_mul, Subalgebra.coe_mul, Polynomial.coeff_mul]
    refine Ideal.sum_mem _ fun uv huv => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at huv
    have h1 : (c : R[X]).coeff uv.1 ∈ I ^ uv.1 := (mem_reesAlgebra_iff I _).1 c.2 uv.1
    have h2 := Ideal.mul_mem_mul h1 (hf uv.2)
    rw [← pow_add, show uv.1 + (uv.2 + 1) = i + 1 by omega] at h2
    exact h2

theorem mem_Jid (I : Ideal R) (f : reesAlgebra I) :
    f ∈ Jid I ↔ ∀ i, (f : R[X]).coeff i ∈ I ^ (i + 1) := Iff.rfl

theorem lemK [IsNoetherianRing R] (I : Ideal R) :
    ∃ D, ∀ n ≥ D, ∀ c ∈ I ^ n, (∀ g ∈ I, c * g ∈ I ^ (n + 2)) → c ∈ I ^ (n + 1) := by
  obtain ⟨G, hG⟩ := IsNoetherian.noetherian (Kid I)
  obtain ⟨D, hD⟩ : ∃ D, D = G.sup (fun f : reesAlgebra I => (f : R[X]).natDegree) + 1 :=
    ⟨_, rfl⟩
  have main : ∀ f ∈ Kid I, ∀ n ≥ D, (f : R[X]).coeff n ∈ I ^ (n + 1) := by
    intro f hf
    rw [← hG] at hf
    induction hf using Submodule.span_induction with
    | mem x hx =>
      intro n hn
      have hle := Finset.le_sup (f := fun f : reesAlgebra I => (f : R[X]).natDegree)
        (Finset.mem_coe.1 hx)
      have hlt : (x : R[X]).natDegree < n := by
        omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt]
      exact Ideal.zero_mem _
    | zero =>
      intro n _
      rw [Subalgebra.coe_zero, Polynomial.coeff_zero]
      exact Ideal.zero_mem _
    | add x y _ _ hx hy =>
      intro n hn
      rw [Subalgebra.coe_add, Polynomial.coeff_add]
      exact Ideal.add_mem _ (hx n hn) (hy n hn)
    | smul a x hxs hx =>
      intro n hn
      have hxK : x ∈ Kid I := by rw [← hG]; exact hxs
      rw [smul_eq_mul, Subalgebra.coe_mul, Polynomial.coeff_mul]
      refine Ideal.sum_mem _ fun uv huv => ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at huv
      have ha : (a : R[X]).coeff uv.1 ∈ I ^ uv.1 := (mem_reesAlgebra_iff I _).1 a.2 uv.1
      by_cases hv : D ≤ uv.2
      · have h2 := Ideal.mul_mem_mul ha (hx uv.2 hv)
        rw [← pow_add, show uv.1 + (uv.2 + 1) = n + 1 by omega] at h2
        exact h2
      · have hu : 1 ≤ uv.1 := by omega
        have ha' : (a : R[X]).coeff uv.1 ∈ I ^ (uv.1 - 1 + 1) := by
          rw [Nat.sub_add_cancel hu]; exact ha
        have h2 := helper3 I ((mem_Kid I x).1 hxK uv.2) ha'
        rw [show uv.1 - 1 + uv.2 + 2 = n + 1 by omega] at h2
        exact h2
  refine ⟨D, fun n hn c hc hcI => ?_⟩
  have hm : Polynomial.monomial n c ∈ reesAlgebra I := reesAlgebra.monomial_mem.2 hc
  have hK : (⟨Polynomial.monomial n c, hm⟩ : reesAlgebra I) ∈ Kid I := by
    rw [mem_Kid]
    intro i g hg
    show (Polynomial.monomial n c).coeff i * g ∈ I ^ (i + 2)
    rw [Polynomial.coeff_monomial]
    split_ifs with h
    · subst h
      exact hcI g hg
    · rw [zero_mul]
      exact Ideal.zero_mem _
  have := main _ hK n hn
  have e : ((⟨Polynomial.monomial n c, hm⟩ : reesAlgebra I) : R[X]).coeff n = c :=
    Polynomial.coeff_monomial_same n c
  rw [e] at this
  exact this

theorem A_mono [IsNoetherianRing R] (I : Ideal R) : ∃ D, ∀ n ≥ D, Aset I n ⊆ Aset I (n + 1) := by
  obtain ⟨D, hD⟩ := lemK I
  obtain ⟨T, hT⟩ := IsNoetherian.noetherian I
  refine ⟨D, fun n hn p hpA => ?_⟩
  obtain ⟨hp, x, hx, hpx⟩ := hpA
  have hinf : T.inf (fun g => (I ^ (n + 2)).colon {g * x}) ≤ p := by
    intro r hr
    rw [Submodule.mem_finsetInf] at hr
    have h1 : ∀ g ∈ I, r * x * g ∈ I ^ (n + 2) := by
      intro g hg
      rw [← hT] at hg
      induction hg using Submodule.span_induction with
      | mem g hg =>
        have := hr g (Finset.mem_coe.1 hg)
        rw [Submodule.mem_colon_singleton, smul_eq_mul] at this
        rw [mul_assoc, mul_comm x g]
        exact this
      | zero =>
        rw [mul_zero]
        exact Ideal.zero_mem _
      | add g h _ _ hg hh =>
        rw [mul_add]
        exact Ideal.add_mem _ hg hh
      | smul a g _ ih =>
        rw [smul_eq_mul, mul_left_comm]
        exact Ideal.mul_mem_left _ a ih
    exact (hpx r).2 (hD n hn (r * x) (Ideal.mul_mem_left _ r hx) h1)
  obtain ⟨g, hgT, hg⟩ := (Ideal.IsPrime.inf_le' hp).1 hinf
  have hgI : g ∈ I := by
    rw [← hT]
    exact Submodule.subset_span (Finset.mem_coe.2 hgT)
  refine ⟨hp, g * x, ?_, fun r => ⟨fun hr => ?_, fun hr => hg ?_⟩⟩
  · rw [pow_succ']
    exact Ideal.mul_mem_mul hgI hx
  · have h1 := (hpx r).1 hr
    have h2 := Ideal.mul_mem_mul hgI h1
    rw [← pow_succ', mul_left_comm] at h2
    exact h2
  · rw [Submodule.mem_colon_singleton, smul_eq_mul]
    exact hr

theorem exists_prime_ann {A B M : Type*} [CommRing A] [CommRing B] [Algebra A B]
    [IsNoetherianRing B] [AddCommGroup M] [Module B M] (p : Ideal A) (hp : p.IsPrime) (y0 : M)
    (hy0 : ((⊥ : Submodule B M).colon {y0}).comap (algebraMap A B) = p) :
    ∃ Q ∈ associatedPrimes B M, Q.comap (algebraMap A B) = p := by
  have mem_ann : ∀ (y : M) (s : B), s ∈ (⊥ : Submodule B M).colon {y} ↔ s • y = 0 :=
    fun y s => by rw [Submodule.mem_colon_singleton, Submodule.mem_bot]
  obtain ⟨Q, ⟨y, rfl, hQ⟩, hmax⟩ := set_has_maximal_iff_noetherian.mpr
    (inferInstance : IsNoetherian B B)
    {Q : Ideal B | ∃ y : M, Q = (⊥ : Submodule B M).colon {y} ∧ Q.comap (algebraMap A B) = p}
    ⟨_, y0, rfl, hy0⟩
  have key : ∀ z : M, (⊥ : Submodule B M).colon {y} ≤ (⊥ : Submodule B M).colon {z} →
      ((⊥ : Submodule B M).colon {z}).comap (algebraMap A B) = p →
      (⊥ : Submodule B M).colon {z} = (⊥ : Submodule B M).colon {y} := by
    intro z hle hz
    by_contra hne
    exact hmax _ ⟨z, rfl, hz⟩ (lt_of_le_of_ne hle (Ne.symm hne))
  have hsub : ∀ s : B, (⊥ : Submodule B M).colon {y} ≤ (⊥ : Submodule B M).colon {s • y} := by
    intro s t ht
    rw [mem_ann] at ht ⊢
    rw [smul_smul, mul_comm, ← smul_smul, ht, smul_zero]
  have hprime : ((⊥ : Submodule B M).colon {y}).IsPrime := by
    rw [Ideal.isPrime_iff]
    refine ⟨?_, ?_⟩
    · intro htop
      apply hp.ne_top
      rw [← hQ, htop, Ideal.comap_top]
    · intro a b hab
      by_contra hcon
      rw [not_or] at hcon
      obtain ⟨ha, hb⟩ := hcon
      have hle : p ≤ ((⊥ : Submodule B M).colon {a • y}).comap (algebraMap A B) := by
        rw [← hQ]
        exact Ideal.comap_mono (hsub a)
      by_cases heq : ((⊥ : Submodule B M).colon {a • y}).comap (algebraMap A B) = p
      · apply hb
        rw [← key _ (hsub a) heq, mem_ann, smul_smul, mul_comm, ← mem_ann]
        exact hab
      · obtain ⟨r, hr1, hr2⟩ := SetLike.exists_of_lt (lt_of_le_of_ne hle (Ne.symm heq))
        rw [Ideal.mem_comap, mem_ann] at hr1
        have hz : ((⊥ : Submodule B M).colon {algebraMap A B r • y}).comap (algebraMap A B)
            = p := by
          ext t
          have e : algebraMap A B t • algebraMap A B r • y = 0 ↔ t * r ∈ p := by
            rw [← hQ, Ideal.mem_comap, mem_ann, map_mul, smul_smul]
          rw [Ideal.mem_comap, mem_ann, e]
          exact ⟨fun h => (hp.mem_or_mem h).resolve_right hr2, fun h => Ideal.mul_mem_right r p h⟩
        apply ha
        rw [← key _ (hsub (algebraMap A B r)) hz, mem_ann, smul_smul, mul_comm, ← smul_smul, hr1]
  exact ⟨_, isAssociatedPrime_iff.mpr ⟨hprime, y, rfl⟩, hQ⟩

set_option synthInstance.maxHeartbeats 400000 in
theorem A_fin [IsNoetherianRing R] (I : Ideal R) :
    ∃ F : Set (Ideal R), F.Finite ∧ ∀ n, Aset I n ⊆ F := by
  refine ⟨Ideal.comap (algebraMap R (reesAlgebra I)) ''
      associatedPrimes (reesAlgebra I) (reesAlgebra I ⧸ Jid I),
    (associatedPrimes.finite _ _).image _, ?_⟩
  intro n p hpA
  obtain ⟨hp, x, hx, hpx⟩ := hpA
  have hm : Polynomial.monomial n x ∈ reesAlgebra I := reesAlgebra.monomial_mem.2 hx
  have hy0 : ((⊥ : Submodule (reesAlgebra I) (reesAlgebra I ⧸ Jid I)).colon
      {Ideal.Quotient.mk (Jid I) ⟨Polynomial.monomial n x, hm⟩}).comap
        (algebraMap R (reesAlgebra I)) = p := by
    ext r
    rw [Ideal.mem_comap, Submodule.mem_colon_singleton, Submodule.mem_bot, smul_mk',
      Ideal.Quotient.eq_zero_iff_mem, mem_Jid, hpx r]
    have hc : ((algebraMap R (reesAlgebra I) r * ⟨Polynomial.monomial n x, hm⟩ :
        reesAlgebra I) : R[X]) = Polynomial.monomial n (r * x) := by
      rw [Subalgebra.coe_mul, Subalgebra.coe_algebraMap, Polynomial.algebraMap_eq]
      show Polynomial.C r * Polynomial.monomial n x = _
      rw [Polynomial.C_mul_monomial]
    rw [hc]
    constructor
    · intro h
      have := h n
      rw [Polynomial.coeff_monomial_same] at this
      exact this
    · intro h i
      rw [Polynomial.coeff_monomial]
      split_ifs with hi
      · subst hi
        exact h
      · exact Ideal.zero_mem _
  obtain ⟨Q, hQ, hQp⟩ := exists_prime_ann (B := reesAlgebra I)
    (M := reesAlgebra I ⧸ Jid I) p hp _ hy0
  exact ⟨Q, hQ, hQp⟩

end Main

theorem nat_anti_stab (g : ℕ → ℕ) (hg : ∀ n, g (n + 1) ≤ g n) : ∃ N, ∀ n ≥ N, g n = g N := by
  classical
  have hex : ∃ k, ∃ n, g n = k := ⟨g 0, 0, rfl⟩
  obtain ⟨N, hN⟩ := Nat.find_spec hex
  refine ⟨N, fun n hn => ?_⟩
  have h1 : g n ≤ g N := antitone_nat_of_succ_le hg hn
  have h2 : Nat.find hex ≤ g n := Nat.find_min' hex ⟨n, rfl⟩
  omega

theorem set_anti_stab {α : Type*} (s : ℕ → Set α) (hs : ∀ n, s (n + 1) ⊆ s n)
    (h0 : (s 0).Finite) : ∃ N, ∀ n ≥ N, s n = s N := by
  have hanti : Antitone s := antitone_nat_of_succ_le hs
  have hfin : ∀ n, (s n).Finite := fun n => h0.subset (hanti (Nat.zero_le n))
  obtain ⟨N, hN⟩ := nat_anti_stab (fun n => (s n).ncard)
    (fun n => Set.ncard_le_ncard (hs n) (hfin n))
  refine ⟨N, fun n hn => ?_⟩
  have e : (s n).ncard = (s N).ncard := hN n hn
  exact Set.eq_of_subset_of_ncard_le (hanti hn) e.symm.le (hfin N)

theorem set_mono_stab {α : Type*} (s : ℕ → Set α) (hs : ∀ n, s n ⊆ s (n + 1)) (F : Set α)
    (hF : F.Finite) (hsF : ∀ n, s n ⊆ F) : ∃ N, ∀ n ≥ N, s n = s N := by
  obtain ⟨N, hN⟩ := set_anti_stab (fun n => F \ s n)
    (fun n a ha => ⟨ha.1, fun h => ha.2 (hs n h)⟩) (hF.subset Set.sdiff_subset)
  refine ⟨N, fun n hn => ?_⟩
  have e : F \ s n = F \ s N := hN n hn
  ext a
  constructor
  · intro ha
    by_contra hb
    have h3 : a ∈ F \ s N := ⟨hsF n ha, hb⟩
    rw [← e] at h3
    exact h3.2 ha
  · intro ha
    by_contra hb
    have h3 : a ∈ F \ s n := ⟨hsF N ha, hb⟩
    rw [e] at h3
    exact h3.2 ha

theorem brodmann {R : Type*} [CommRing R] [IsNoetherianRing R] (I : Ideal R) :
    ∃ N, ∀ n ≥ N, associatedPrimes R (R ⧸ I ^ n) = associatedPrimes R (R ⧸ I ^ N) := by
  obtain ⟨D, hD⟩ := A_mono I
  obtain ⟨F, hF, hAF⟩ := A_fin I
  obtain ⟨N1, hN1⟩ := set_mono_stab (fun k => Aset I (D + k))
    (fun k => hD (D + k) (Nat.le_add_right D k)) F hF (fun k => hAF _)
  have hA : ∀ n ≥ D + N1, Aset I n = Aset I (D + N1) := by
    intro n hn
    have h := hN1 (n - D) (by omega)
    have h' : Aset I (D + (n - D)) = Aset I (D + N1) := h
    rw [show D + (n - D) = n by omega] at h'
    exact h'
  have hdec : ∀ n ≥ D + N1 + 1,
      associatedPrimes R (R ⧸ I ^ (n + 1)) ⊆ associatedPrimes R (R ⧸ I ^ n) := by
    intro n hn p hp
    rcases F2 I n hp with h | h
    · have e1 := hA n (by omega)
      have e2 := hA (n - 1) (by omega)
      have h3 : p ∈ Aset I (n - 1) := by rw [e2, ← e1]; exact h
      have h4 := F1 I (n - 1) h3
      rw [show n - 1 + 1 = n by omega] at h4
      exact h4
    · exact h
  obtain ⟨N2, hN2⟩ := set_anti_stab (fun k => associatedPrimes R (R ⧸ I ^ (D + N1 + 1 + k)))
    (fun k => hdec (D + N1 + 1 + k) (by omega)) (associatedPrimes.finite _ _)
  refine ⟨D + N1 + 1 + N2, fun n hn => ?_⟩
  have h := hN2 (n - (D + N1 + 1)) (by omega)
  have h' : associatedPrimes R (R ⧸ I ^ (D + N1 + 1 + (n - (D + N1 + 1)))) =
      associatedPrimes R (R ⧸ I ^ (D + N1 + 1 + N2)) := h
  rw [show D + N1 + 1 + (n - (D + N1 + 1)) = n by omega] at h'
  exact h'

end OMAPf

theorem OMA.solution : type_of% @OMA.S_mo_137738.main := by
  intro K _ r S
  exact OMAPf.brodmann _
