import OMAReductions.R_oeis_a389789_R1_H1_R1

-- Reduction oeis-a389789.R1.H1.R1.H1.R1 of step oeis-a389789.R1.H1.R1.H1
-- Credit: @pRizz

/-!
Verify the small residue-one inputs and use the gap-six classes modulo thirty
for the remaining inputs. The chosen classes exclude all interior primes.
-/

namespace OMA.R_oeis_a389789_R1_H1_R1_H1_R1

open OMA.S_oeis_a389789 (prime)

noncomputable section

def H1 : Prop :=
  ∀ n : Nat, 298<n → n%3=1 → (2*n+1)%5 ≠ 3 →
    (let good := fun (t : Nat) =>
      0 < Nat.count Nat.Prime (t+1) ∧
        prime (Nat.count Nat.Prime (t+1)) + sInf {r : Nat | r.Prime ∧ t+1 ≤ r} = 2*t
     let shift := fun i : Fin 5 => ([12,15,18,21,26] : List Nat)[i.val]?.getD 0
     ¬(2*n-7).Prime ∧ ¬(2*n-11).Prime ∧ ¬(2*n-17).Prime ∧
       (∀ i : Fin 5, ¬(2*n+1-2*shift i).Prime) ∧ ¬good (n-1) ∧ ¬good (n-2)) →
    ∃ q : Nat, 5<q ∧ q%30=1 ∧ q.Prime ∧ (q+6).Prime ∧ (2*n+1-2*q-6).Prime

def H2 : Prop :=
  ∀ n : Nat, 298<n → n%3=1 → (2*n+1)%5 = 3 →
    (let good := fun (t : Nat) =>
      0 < Nat.count Nat.Prime (t+1) ∧
        prime (Nat.count Nat.Prime (t+1)) + sInf {r : Nat | r.Prime ∧ t+1 ≤ r} = 2*t
     let shift := fun i : Fin 5 => ([12,15,18,21,26] : List Nat)[i.val]?.getD 0
     ¬(2*n-7).Prime ∧ ¬(2*n-11).Prime ∧ ¬(2*n-17).Prime ∧
       (∀ i : Fin 5, ¬(2*n+1-2*shift i).Prime) ∧ ¬good (n-1) ∧ ¬good (n-2)) →
    ∃ q : Nat, 5<q ∧ q%30=23 ∧ q.Prime ∧ (q+6).Prime ∧ (2*n+1-2*q-6).Prime

theorem main : H1 → H2 → OMA.R_oeis_a389789_R1_H1_R1.H1 := by
  intro hone htwentyThree
  let good (t : Nat) : Prop :=
    0 < Nat.count Nat.Prime (t+1) ∧
      prime (Nat.count Nat.Prime (t+1)) +
        sInf {r : Nat | r.Prime ∧ t+1 ≤ r} = 2*t

  let extraShift (i : Fin 5) : Nat := ([12,15,18,21,26] : List Nat)[i.val]?.getD 0

  let uncovered (n : Nat) : Prop :=
    ¬(2*n-7).Prime ∧ ¬(2*n-11).Prime ∧ ¬(2*n-17).Prime ∧
      (∀ i : Fin 5, ¬(2*n+1-2*extraShift i).Prime) ∧ ¬good (n-1) ∧ ¬good (n-2)

  let cover (n : Nat) : Prop := ∃ t : Nat, good t ∧ (2*n+1-2*t).Prime

  have residue_forced {n t : Nat} (hn : n%3=1) (hu : uncovered n) (hg : good t)
      (hp : (2*n+1-2*t).Prime) : t%3=1 ∨ t%3=2 := by
    by_contra! h
    have ht0 : t%3=0 := by omega
    have hp2 := hp.two_le
    have hp3 : 3 ∣ 2*n+1-2*t := by omega
    have heq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp hp3
    have hmid : t=n-1 := by omega
    exact hu.2.2.2.2.1 (hmid ▸ hg)


  let Balanced (t q r : Nat) : Prop :=
    q.Prime ∧ r.Prime ∧ q ≤ t ∧ t < r ∧ q+r=2*t ∧
      ∀ s, q<s → s<r → ¬s.Prime

  have stable_count {a b : Nat} (hab : a ≤ b)
      (none : ∀ s, a ≤ s → s < b → ¬s.Prime) :
      Nat.count Nat.Prime a = Nat.count Nat.Prime b := by
    have h := Nat.count_monotone Nat.Prime hab
    by_contra! he
    have hin := lt_of_le_of_ne h he
    obtain ⟨s,hs,hprime⟩ := Nat.exists_of_count_lt_count hin
    exact none s (Set.mem_Ico.mp hs).1 (Set.mem_Ico.mp hs).2 hprime

  have good_iff_balanced (t : Nat) : good t ↔ ∃ q r, Balanced t q r := by
    constructor
    · rintro ⟨hcnt,hbal⟩
      let c := Nat.count Nat.Prime (t+1)
      let q := Nat.nth Nat.Prime (c-1)
      let r := Nat.nth Nat.Prime c
      have hq : q.Prime := Nat.prime_nth_prime _
      have hr : r.Prime := Nat.prime_nth_prime _
      have hlt : c-1 < c := by omega
      have hqt : q < t+1 := Nat.nth_lt_of_lt_count hlt
      have htr : t+1 ≤ r := Nat.le_nth_count Nat.infinite_setOfPred_prime _
      have hsum : q+r=2*t := by
        change prime (Nat.count Nat.Prime (t+1)) + Nat.nth Nat.Prime (Nat.count Nat.Prime (t+1)) = 2*t
        rw [Nat.nth_count_eq_sInf]
        exact hbal
      refine ⟨q,r,hq,hr,by omega,by omega,hsum,?_⟩
      intro s hqs hsr hprime
      have hqcount : Nat.count Nat.Prime q = c-1 :=
        Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime _
      have hrcount : Nat.count Nat.Prime r = c :=
        Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime _
      have hQ := Nat.count_strict_mono hq hqs
      have hR := Nat.count_strict_mono hprime hsr
      omega
    · rintro ⟨q,r,hq,hr,hqt,htr,hsum,hgap⟩
      have hleft : Nat.count Nat.Prime (q+1) = Nat.count Nat.Prime (t+1) :=
        stable_count (by omega) (fun s _ hs => hgap s (by omega) (by omega))
      have hright : Nat.count Nat.Prime (t+1) = Nat.count Nat.Prime r :=
        stable_count (by omega) (fun s hs hr' => hgap s (by omega) hr')
      rw [Nat.count_succ,if_pos hq] at hleft
      have hcount : 0 < Nat.count Nat.Prime (t+1) := by omega
      have hp : prime (Nat.count Nat.Prime (t+1)) = q := by
        rw [← hleft,prime,Nat.add_sub_cancel,Nat.nth_count hq]
      have hn : sInf {r : Nat | r.Prime ∧ t+1 ≤ r} = r := by
        rw [← Nat.nth_count_eq_sInf, hright,Nat.nth_count hr]
      refine ⟨hcount,?_⟩
      rwa [hp,hn]


  let gapSixResidue (n : Nat) : Nat :=
    if (2*n+1)%5 = 3 then 23 else 1

  have coprime30 {x : Nat} (h2 : ¬ 2 ∣ x) (h3 : ¬ 3 ∣ x) (h5 : ¬ 5 ∣ x) :
      x.Coprime 30 := by
    rw [show (30:Nat) = 2*(3*5) by decide, Nat.coprime_mul_iff_right,
      Nat.coprime_mul_iff_right]
    exact ⟨(Nat.prime_two.coprime_iff_not_dvd.mpr h2).symm,
      (Nat.prime_three.coprime_iff_not_dvd.mpr h3).symm,
      ((by decide : (5:Nat).Prime).coprime_iff_not_dvd.mpr h5).symm⟩

  have no_between {q : Nat} (hbig : 5 < q) (hodd : q%2=1)
      (h₂ : ∃ d, d.Prime ∧ d ≤ 5 ∧ d ∣ q+2)
      (h₄ : ∃ d, d.Prime ∧ d ≤ 5 ∧ d ∣ q+4) :
      ∀ s, q<s → s<q+6 → ¬ s.Prime := by
    intro s hqs hsr hp
    have hs : s=q+2 ∨ s=q+4 ∨ s%2=0 := by omega
    rcases hs with he | he | he
    · subst s
      obtain ⟨d,hd,hle,hdiv⟩ := h₂
      have he := (Nat.prime_dvd_prime_iff_eq hd hp).mp hdiv
      omega
    · subst s
      obtain ⟨d,hd,hle,hdiv⟩ := h₄
      have he := (Nat.prime_dvd_prime_iff_eq hd hp).mp hdiv
      omega
    · have heq := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp (Nat.dvd_of_mod_eq_zero he)
      omega

  have gap_six_local_conditions {n p q : Nat} (hn : n%3=1) (hbig : 5<q)
      (hq : q%30 = gapSixResidue n) (hsum : p+q+(q+6)=2*n+1) :
      (p*q*(q+6)).Coprime 30 ∧ ∀ s, q<s → s<q+6 → ¬ s.Prime := by
    by_cases h5 : (2*n+1)%5=3
    · simp only [gapSixResidue,if_pos h5] at hq
      have hpC : p.Coprime 30 := coprime30 (by omega) (by omega) (by omega)
      have hqC : q.Coprime 30 := coprime30 (by omega) (by omega) (by omega)
      have hrC : (q+6).Coprime 30 := coprime30 (by omega) (by omega) (by omega)
      exact ⟨(hpC.mul_left hqC).mul_left hrC,
        no_between hbig (by omega) ⟨5,by decide,by decide,by omega⟩
          ⟨3,by decide,by decide,by omega⟩⟩
    · simp only [gapSixResidue,if_neg h5] at hq
      have hpC : p.Coprime 30 := coprime30 (by omega) (by omega) (by omega)
      have hqC : q.Coprime 30 := coprime30 (by omega) (by omega) (by omega)
      have hrC : (q+6).Coprime 30 := coprime30 (by omega) (by omega) (by omega)
      exact ⟨(hpC.mul_left hqC).mul_left hrC,
        no_between hbig (by omega) ⟨3,by decide,by decide,by omega⟩
          ⟨5,by decide,by decide,by omega⟩⟩

  have cover_of_gap_six_candidate {n p q : Nat} (hn : n%3=1) (hbig : 5<q)
      (hq : q%30 = gapSixResidue n) (hsum : p+q+(q+6)=2*n+1)
      (hp : p.Prime) (hqprime : q.Prime) (hrprime : (q+6).Prime) :
      cover n := by
    have hgap := (gap_six_local_conditions hn hbig hq hsum).2
    refine ⟨q+3,(good_iff_balanced _).mpr
      ⟨q,q+6,hqprime,hrprime,by omega,by omega,by omega,hgap⟩,?_⟩
    rwa [show 2*n+1-2*(q+3)=p by omega]


  let shortMidpoint (i : Fin 7) : Nat :=
    ([26,4,34,50,170,15,64] : List Nat)[i.val]?.getD 0

  have good_from_window {t q r : Nat} (hq : q.Prime) (hr : r.Prime)
      (hqt : q ≤ t) (htr : t < r) (hsum : q+r=2*t)
      (none : ∀ s ∈ Finset.Ioo q r, ¬s.Prime) : good t :=
    (good_iff_balanced _).mpr
      ⟨q,r,hq,hr,hqt,htr,hsum,fun s hqs hsr => none s (Finset.mem_Ioo.mpr ⟨hqs,hsr⟩)⟩

  set_option maxRecDepth 8000 in
  have short_good (i : Fin 7) : good (shortMidpoint i) := by
    fin_cases i <;> dsimp [shortMidpoint]
    · exact good_from_window (q:=23) (r:=29) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide +kernel)
    · exact good_from_window (q:=3) (r:=5) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide +kernel)
    · exact good_from_window (q:=31) (r:=37) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide +kernel)
    · exact good_from_window (q:=47) (r:=53) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide +kernel)
    · exact good_from_window (q:=167) (r:=173) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide +kernel)
    · exact good_from_window (q:=13) (r:=17) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide +kernel)
    · exact good_from_window (q:=61) (r:=67) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide +kernel)

  set_option maxRecDepth 10000 in
  set_option maxHeartbeats 6000000 in
  have short_cover_table :
      ∀ n : Fin 299, 4<n.val → n.val%3=1 →
        ∃ i : Fin 7, (2*n.val+1-2*shortMidpoint i).Prime := by
    dsimp [shortMidpoint]
    decide +kernel

  have short_cover {n : Nat} (hn : 4<n) (hmax : n≤298) (h3 : n%3=1) : cover n := by
    obtain ⟨i,hi⟩ := short_cover_table ⟨n,by omega⟩ hn h3
    exact ⟨shortMidpoint i,short_good i,hi⟩

  have assignment_of_gap_six_split
      (one : ∀ n : Nat, 298<n → n%3=1 → (2*n+1)%5 ≠ 3 → uncovered n →
        ∃ q : Nat, 5<q ∧ q%30=1 ∧ q.Prime ∧ (q+6).Prime ∧ (2*n+1-2*q-6).Prime)
      (twentyThree : ∀ n : Nat, 298<n → n%3=1 → (2*n+1)%5 = 3 → uncovered n →
        ∃ q : Nat, 5<q ∧ q%30=23 ∧ q.Prime ∧ (q+6).Prime ∧ (2*n+1-2*q-6).Prime) :
      OMA.R_oeis_a389789_R1_H1_R1.H1 := by
    change ∀ n : Nat, 4<n → uncovered n → n%3=1 →
      ∃ t : Nat, good t ∧ (2*n+1-2*t).Prime ∧ (t%3=1 ∨ t%3=2)
    intro n hn hu h3
    have hc : cover n := by
      by_cases hsmall : n≤298
      · exact short_cover hn hsmall h3
      · have hlarge : 298<n := by omega
        have hex : ∃ q : Nat, 5<q ∧ q%30=gapSixResidue n ∧ q.Prime ∧
            (q+6).Prime ∧ (2*n+1-2*q-6).Prime := by
          by_cases h5 : (2*n+1)%5 = 3
          · simpa only [gapSixResidue,if_pos h5] using twentyThree n hlarge h3 h5 hu
          · simpa only [gapSixResidue,if_neg h5] using one n hlarge h3 h5 hu
        obtain ⟨q,hqbig,hq,hqprime,hrprime,hp⟩ := hex
        have hp2 := hp.two_le
        have he : (2*n+1-2*q-6)+q+(q+6)=2*n+1 := by omega
        exact cover_of_gap_six_candidate h3 hqbig hq he hp hqprime hrprime
    obtain ⟨t,hg,hp⟩ := hc
    exact ⟨t,hg,hp,residue_forced h3 hu hg hp⟩

  exact assignment_of_gap_six_split hone htwentyThree

end

end OMA.R_oeis_a389789_R1_H1_R1_H1_R1
