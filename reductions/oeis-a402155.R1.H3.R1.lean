import OMAReductions.R_oeis_a402155_R1

/-!
# First arrivals at the two horizontal frontiers of a rotor walk

Source: https://oeis.org/A402155
Credit: @gearashi

A walker that enters a previously untouched column goes straight down to its
landing site. This reduces the ordering of landing sites to two estimates for
the horizontal range after m(m+1) completed walks. The estimates are hypotheses.
-/

namespace OMA.R_oeis_a402155_R1_H3_R1

open OMA.S_oeis_a402155

private lemma advance (t : ℕ) : st (t+1) = step (st t) := by
  simp [st, Function.iterate_succ_apply']

private lemma height_nonneg (t : ℕ) : 0 ≤ (st t).pos.2 := by
  induction t with
  | zero => decide
  | succ t ih =>
    rw [advance]
    unfold step
    split
    · exact (by decide : (0 : ℤ) ≤ 1)
    · change 0 ≤ (st t).pos.2 + (dir _).2
      have hmin (r : ℕ) : (-1 : ℤ) ≤ (dir r).2 := by
        unfold dir
        split <;> first | decide | (split <;> first | decide | (split <;> decide))
      have := hmin ((st t).rot (st t).pos)
      omega

private lemma unvisited_rotor (t : ℕ) (v : ℤ × ℤ)
    (h : ∀ s < t, (st s).pos ≠ v) : (st t).rot v = 0 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have ht := h t (by omega)
    have hi := ih (fun s hs => h s (by omega))
    rw [advance]
    unfold step
    split
    · exact hi
    · simpa [Function.update_of_ne (Ne.symm ht)] using hi

private lemma descend (k : ℕ) (s : St) (x y : ℤ)
    (hpos : s.pos = (x,y)) (hrot : ∀ z ≤ y, s.rot (x,z) = 0)
    (hk : (k : ℤ) ≤ y) :
    (step^[k] s).pos = (x,y-k) := by
  induction k generalizing s y with
  | zero => simpa using hpos
  | succ k ih =>
    have hy : y ≠ 0 := by omega
    have heq : step s =
        ⟨Function.update s.rot (x,y) 1, (x,y-1)⟩ := by
      simp [step,hpos,hy,hrot y le_rfl,dir,sub_eq_add_neg]
    have hrs (z : ℤ) (hz : z ≤ y - 1) : (step s).rot (x,z) = 0 := by
      have hd : (x,z) ≠ (x,y) := by intro h; have := congrArg Prod.snd h; simp at this; omega
      simpa [heq, Function.update_of_ne hd] using hrot z (by omega)
    rw [Function.iterate_succ_apply]
    have h := ih (step s) (y-1) (by rw [heq]) hrs (by omega)
    convert h using 2
    push_cast
    ring

private lemma advance_many (u k : ℕ) : st (u+k) = step^[k] (st u) := by
  unfold st
  rw [Nat.add_comm,Function.iterate_add_apply]

/-- A first visit to a column leads to an axis hit in that column before the
process can be in another column. -/
private lemma landed_before {x : ℤ} {t : ℕ}
    (visited : ∃ u < t, (st u).pos.1 = x) (leftColumn : (st t).pos.1 ≠ x) :
    ∃ s < t, (st s).pos = (x,0) := by
  classical
  obtain ⟨u, hut, hu⟩ := visited
  let existsVisit : ∃ v, (st v).pos.1 = x := ⟨u,hu⟩
  let v := Nat.find existsVisit
  have hv : (st v).pos.1 = x := Nat.find_spec existsVisit
  have hvt : v < t := lt_of_le_of_lt (Nat.find_min' existsVisit hu) hut
  let y := (st v).pos.2
  have hr (z : ℤ) : (st v).rot (x,z) = 0 := by
    apply unvisited_rotor
    intro i hi he
    exact Nat.find_min existsVisit hi (congrArg Prod.fst he)
  have hy : 0 ≤ y := height_nonneg v
  have path (k : ℕ) (hk : (k : ℤ) ≤ y) : (st (v+k)).pos = (x,y-k) := by
    rw [advance_many]
    apply descend k (st v) x y (Prod.ext hv rfl) (fun z _ => hr z) hk
  have before : v + y.toNat < t := by
    by_contra! contra
    have hk : ((t-v : ℕ) : ℤ) ≤ y := by omega
    have h := congrArg Prod.fst (path (t-v) hk)
    rw [Nat.add_sub_of_le hvt.le] at h
    exact leftColumn h
  refine ⟨v+y.toNat,before,?_⟩
  simpa [Int.toNat_of_nonneg hy] using path y.toNat (by omega)

/-- By the time m(m+1) walkers have landed, the walk has reached column m. -/
def H1 : Prop :=
  ∀ m : ℕ, 0 < m → ∀ t : ℕ,
    m * (m + 1) ≤ Nat.count (fun u => (st u).pos.2 = 0) t →
    ∃ u < t, (st u).pos.1 = (m : ℤ)

/-- Before m(m+1) walkers have landed, the walk stays to the right of column -m. -/
def H2 : Prop :=
  ∀ m : ℕ, 0 < m → ∀ t : ℕ,
    Nat.count (fun u => (st u).pos.2 = 0) t < m * (m + 1) →
    -(m : ℤ) < (st t).pos.1

theorem main : H1 → H2 → OMA.R_oeis_a402155_R1.H3 := by
  classical
  intro east west m hm n hn landing
  let M := m.toNat
  have hM : (M : ℤ) = m := Int.toNat_of_nonneg (by omega)
  have hMpos : 0 < M := by omega
  let p := fun u : ℕ => (st u).pos.2 = 0
  let t := Nat.nth p (n-1)
  have hx : (st t).pos.1 = -m := landing
  have hindex (hf : (Set.ofPred p).Finite) : n - 1 < hf.toFinset.card := by
    by_contra! hn'
    have ht : t = 0 := Nat.nth_of_card_le hf hn'
    rw [ht] at hx
    change 0 = -m at hx
    omega
  have counted : Nat.count p t = n-1 := Nat.count_nth hindex
  have hbound : M*(M+1) ≤ Nat.count (fun u => (st u).pos.2 = 0) t := by
    by_contra! bad
    have h := west M hMpos t bad
    rw [hM,hx] at h
    omega
  obtain ⟨u, hut, hu⟩ := east M hMpos t hbound
  rw [hM] at hu
  obtain ⟨s, hst, hs⟩ := landed_before ⟨u,hut,hu⟩ (by omega)
  have hps : p s := congrArg Prod.snd hs
  have hlt : Nat.count p s < Nat.count p t := Nat.count_strict_mono hps hst
  refine ⟨Nat.count p s + 1,by omega,by omega,?_⟩
  change (st (Nat.nth p (Nat.count p s + 1 - 1))).pos.1 = m
  simpa [Nat.nth_count hps] using congrArg Prod.fst hs

end OMA.R_oeis_a402155_R1_H3_R1
