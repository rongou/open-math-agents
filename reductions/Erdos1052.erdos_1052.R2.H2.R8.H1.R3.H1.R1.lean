import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R8_H1_R3

/-! Partition small primes using a maximal matching of successor divisibilities. -/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R8_H1_R3_H1_R1

/-- Bound a set of small primes with no internal successor divisibility. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    c ≠ 3^7*139^2 → ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2^a*c
      let u := ∏ q ∈ b.primeFactors, (1+q^b.factorization q)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u*(∏ p ∈ S, (1+p)) = (2*b)*(∏ p ∈ S,p) →
      ∀ T ⊆ S.filter (fun p => p ≤ a^2),
        (∀ p ∈ T, ∀ q ∈ T, p ≠ q → ¬ p ∣ q+1) → T.card ≤ K

/-- Bound the size of a matching of successor divisibilities among small primes. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    c ≠ 3^7*139^2 → ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2^a*c
      let u := ∏ q ∈ b.primeFactors, (1+q^b.factorization q)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u*(∏ p ∈ S, (1+p)) = (2*b)*(∏ p ∈ S,p) →
      ∀ D ⊆ S.filter (fun p => p ≤ a^2), ∀ f : ℕ → ℕ,
        Set.InjOn f D → (∀ p ∈ D, f p ∈ S.filter (fun q => q ≤ a^2) ∧
          f p ∉ D ∧ p ∣ f p + 1) → D.card ≤ K

lemma pack (T : Finset ℕ) :
    ∃ D R : Finset ℕ, ∃ f : ℕ → ℕ,
      D ⊆ T ∧ R ⊆ T ∧ Set.InjOn f D ∧
      (∀ p ∈ D, f p ∈ T ∧ f p ∉ D ∧ p ∣ f p + 1) ∧
      (∀ p ∈ R, ∀ q ∈ R, p ≠ q → ¬ p ∣ q+1) ∧
      T.card = 2 * D.card + R.card := by
  classical
  induction T using Finset.strongInductionOn with
  | _ T ih =>
   by_cases h : ∃ p ∈ T, ∃ q ∈ T, p ≠ q ∧ p ∣ q+1
   · obtain ⟨p,hp,q,hq,hpq,hd⟩ := h
     let U := (T.erase p).erase q
     have hq' : q ∈ T.erase p := Finset.mem_erase.mpr ⟨hpq.symm,hq⟩
     have hc : U.card + 2 = T.card := by
       dsimp [U]
       have := Finset.card_erase_add_one hq'
       have := Finset.card_erase_add_one hp
       omega
     obtain ⟨D,R,f,hD,hR,hi,hf,hr,he⟩ := ih U (ssubset_iff_subset_ne.mpr ⟨fun x hx => Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx),fun e => by rw [e] at hc; omega⟩)
     have sub : U ⊆ T := fun x hx => Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx)
     have miss (x) (hx : x ∈ U) : x ≠ p ∧ x ≠ q :=
       ⟨(Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1,(Finset.mem_erase.mp hx).1⟩
     have hpD : p ∉ D := fun z => (miss _ (hD z)).1 rfl
     refine ⟨insert p D,R,Function.update f p q,Finset.insert_subset hp (hD.trans sub),
       hR.trans sub,?_,?_,hr,?_⟩
     · intro x hx y hy e
       change x ∈ insert p D at hx
       change y ∈ insert p D at hy
       rcases Finset.mem_insert.mp hx with ex | hxD <;>
         rcases Finset.mem_insert.mp hy with ey | hyD
       · exact ex.trans ey.symm
       · subst x
         simp [Function.update, (miss _ (hD hyD)).1] at e
         exact ((miss _ (hf _ hyD).1).2 e.symm).elim
       · subst y
         simp [Function.update, (miss _ (hD hxD)).1] at e
         exact ((miss _ (hf _ hxD).1).2 e).elim
       · apply hi hxD hyD
         simpa [Function.update, (miss _ (hD hxD)).1,(miss _ (hD hyD)).1] using e
     · intro x hx
       rcases Finset.mem_insert.mp hx with rfl | hx
       · simp only [Function.update_self]
         exact ⟨hq,(by simp [hpq.symm, show q ∉ D from fun z => (miss _ (hD z)).2 rfl]),hd⟩
       · rw [Function.update_of_ne (miss _ (hD hx)).1]
         obtain ⟨hm,hn,hdiv⟩ := hf _ hx
         exact ⟨sub hm,(by simp [hn,(miss _ hm).1]),hdiv⟩
     · rw [Finset.card_insert_of_notMem hpD]
       omega
   · push Not at h
     exact ⟨∅,T,id,by simp,by rfl,by simp,by simp,h,by simp⟩

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R8_H1_R3.H1 := by
  intro independent matching c hc hpow hne
  obtain ⟨I,hI⟩ := independent c hc hpow hne
  obtain ⟨M,hM⟩ := matching c hc hpow hne
  refine ⟨2*M+I,?_⟩
  intro a S b u ha hs hsub hp he
  obtain ⟨D,R,f,hD,hR,hi,hf,hr,eq⟩ := pack (S.filter (fun p => p ≤ a^2))
  have := hI a S ha hs hsub hp he R hR hr
  have := hM a S ha hs hsub hp he D hD f hi hf
  omega

end OMA.R_Erdos1052_erdos_1052_R2_H2_R8_H1_R3_H1_R1
