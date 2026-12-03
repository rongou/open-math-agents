import OMAStatements.S_oeis_a257329
import Mathlib

namespace OMA.R_oeis_a257329_R1
open OMA.S_oeis_a257329

private def direction (k : ℕ) : ℤ × ℤ :=
  match k%4 with
  | 0 => (1,0)
  | 1 => (0,1)
  | 2 => (-1,0)
  | _ => (0,-1)

private theorem arm_step (t : ℕ) : firstArm (t+1) = firstArm t + direction t.sqrt := by
  rw [firstArm]
  unfold direction
  generalize firstArm t = P
  obtain ⟨x,y⟩ := P
  have hc := Nat.mod_lt t.sqrt (by decide : 0 < 4)
  interval_cases e : t.sqrt%4 <;> simp [Prod.add_def,sub_eq_add_neg]

private theorem leg (k j : ℕ) (hj : j ≤ 2*k+1) :
    firstArm (k^2+j) = firstArm (k^2) + j • direction k := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [←Nat.add_assoc,arm_step,Nat.sqrt_add_eq' k (by omega),ih (by omega),succ_nsmul,add_assoc]

private theorem next_corner (k : ℕ) :
    firstArm ((k+1)^2) = firstArm (k^2) + (2*k+1) • direction k := by
  convert leg k (2*k+1) le_rfl using 2
  ring

private theorem corner (r : ℕ) : firstArm ((4*r)^2) = (-(4*r:ℤ),-(4*r:ℤ)) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [show 4*(r+1) = 4*r+1+1+1+1 by omega,next_corner,next_corner,next_corner,next_corner,ih]
    have h0 : (4*r)%4=0 := by omega
    have h1 : (4*r+1)%4=1 := by omega
    have h2 : (4*r+1+1)%4=2 := by omega
    have h3 : (4*r+1+1+1)%4=3 := by omega
    ext <;> simp [direction,h0,h1,h2,h3,Prod.smul_mk] <;> ring

private def adjacent (n j : ℕ) : Prop :=
  ((cell n).1-(cell j).1).natAbs ≤ 1 ∧ ((cell n).2-(cell j).2).natAbs ≤ 1

private theorem far_after (T B : ℕ) : ∃ n ≥ B, ∀ j < T, ¬ adjacent n j := by
  let r := B+2+(Finset.range T).sup (fun j => (cell j).1.natAbs)
  let n := 4*((4*r)^2)
  have hr : B+2 ≤ r := by dsimp [r];omega
  have hcell : cell n = (-(4*r:ℤ),-(4*r:ℤ)) := by
    simp [n,cell,corner]
  refine ⟨n,?_,?_⟩
  · dsimp [n];nlinarith [Nat.le_self_pow (by decide : 2≠0) (4*r)]
  · intro j hj hadj
    have hbound := Finset.le_sup (s:=Finset.range T) (f:=fun j => (cell j).1.natAbs)
      (Finset.mem_range.mpr hj)
    have hx := hadj.1
    rw [hcell] at hx
    change (-(4*(r:ℤ))-(cell j).1).natAbs ≤ 1 at hx
    dsimp [r] at hx
    omega

private noncomputable def term (n : ℕ) : ℕ :=
  if n<4 then #[2,3,5,7][n]! else sInf {v : ℕ | allowed (placed n) v = true}

private theorem step (n : ℕ) : placed (n+1) = (placed n).push (term n) := rfl

private theorem size (n : ℕ) : (placed n).size = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [step,ih]

private theorem entry {j n : ℕ} (h : j<n) : (placed n)[j]! = term j := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [step,getElem!_pos _ _ (by simp [size];omega)]
    by_cases hj : j<n
    · rw [Array.getElem_push_lt (by simpa [size] using hj)]
      simpa only [getElem!_pos (placed n) j (by simpa [size] using hj)] using ih hj
    · obtain rfl : j=n := by omega
      have e := size j
      simp [Array.getElem_push,e]

private theorem good_iff (n v : ℕ) : allowed (placed n) v = true ↔
    1<v ∧ ∀ j<n, v≠term j ∧ (adjacent n j → v.Coprime (term j)) := by
  simp only [allowed,size,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,
    List.mem_range,ne_eq]
  constructor <;> rintro ⟨hv,h⟩ <;> refine ⟨hv,fun j hj => ?_⟩ <;>
    simpa [entry hj,adjacent,eq_comm] using h j hj

private theorem possible (n : ℕ) (h : ∀ j<n, 0<term j) :
    {v : ℕ | allowed (placed n) v = true}.Nonempty := by
  let M := (Finset.range n).sup term
  obtain ⟨p,hp,hprime⟩ := Nat.exists_infinite_primes (M+1)
  refine ⟨p,(good_iff n p).2 ⟨hprime.one_lt,fun j hj => ?_⟩⟩
  have hj' : term j ≤ M := Finset.le_sup (Finset.mem_range.mpr hj)
  exact ⟨by omega,fun _ => hprime.coprime_iff_not_dvd.mpr
    (fun hd => by have := Nat.le_of_dvd (h j hj) hd;omega)⟩

private theorem good (n : ℕ) : allowed (placed n) (term n) = true := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n<4
    · apply (good_iff n _).2
      constructor
      · interval_cases n <;> decide
      · intro j hj
        interval_cases n <;> interval_cases j <;> constructor <;> intros <;> decide
    · rw [term,if_neg hn]
      change sInf {v : ℕ | allowed (placed n) v = true} ∈ {v : ℕ | allowed (placed n) v = true} 
      exact Nat.sInf_mem (possible n (fun j hj => by
        have := ((good_iff j _).1 (ih j hj)).1
        omega))

private theorem small {n v : ℕ} (hn : 4 ≤ n) (h : allowed (placed n) v = true) :
    term n ≤ v := by
  simpa [term,show ¬n<4 by omega] using
    (Nat.sInf_le (s:={v : ℕ | allowed (placed n) v = true}) h)

private theorem inj : Function.Injective term := by
  intro i j hij
  rcases lt_trichotomy i j with h|h|h
  · exact False.elim ((((good_iff j _).1 (good j)).2 i h).1 hij.symm)
  · exact h
  · exact False.elim ((((good_iff i _).1 (good i)).2 j h).1 hij)

private theorem big_after (m : ℕ) : ∃ T ≥ 4, ∀ j ≥ T, m < term j := by
  have hf := (Set.finite_Iic m).preimage (f:=term) inj.injOn
  obtain ⟨b,hb⟩ := hf.bddAbove
  refine ⟨b+4,by omega,fun j hj => ?_⟩
  by_contra! h
  have e : j ≤ b := hb (show j ∈ term ⁻¹' Set.Iic m from h)
  omega

private theorem occurs_term (j : ℕ) : term j ∈ placed (j+1) := by
  rw [step];exact Array.mem_push_self

private theorem missing_ne {m : ℕ} (h : ¬ ∃ n, m ∈ placed n) (j : ℕ) : m ≠ term j :=
  fun he => h ⟨j+1,he ▸ occurs_term j⟩

private theorem force {m n : ℕ} (hn : 4 ≤ n) (hm : 1 < m) (hv : m < term n)
    (transfer : ∀ z, (term n).Coprime z → m.Coprime z) :
    ∃ r, m ∈ placed r := by
  by_contra h
  have legal := ((good_iff n _).1 (good n)).2
  have ha := (good_iff n m).2 ⟨hm,fun j hj => ⟨missing_ne h j,fun hadj =>
    transfer _ ((legal j hj).2 hadj)⟩⟩
  exact (not_le_of_gt hv) (small hn ha)

private theorem appears_power {p k : ℕ} (hp : p.Prime) (hk : 0<k) :
    ∃ r, p^k ∈ placed r := by
  have hm : 1<p^k := one_lt_pow₀ hp.one_lt (by omega)
  by_contra h
  obtain ⟨T,hT,hbig⟩ := big_after (p^k)
  have outside (j : ℕ) (hj : T≤j) : ¬p ∣ term j := by
    intro hd
    apply h (force (by omega) hm (hbig j hj) ?_)
    exact fun z hc => (Nat.Coprime.of_dvd_left hd hc).pow_left _
  obtain ⟨n,hn,hfar⟩ := far_after T T
  have ha : allowed (placed n) (p^k) = true := by
    apply (good_iff n _).2
    refine ⟨hm,fun j hj => ⟨missing_ne h j,fun adj => ?_⟩⟩
    by_cases hearly : j<T
    · exact False.elim (hfar j hearly adj)
    · exact (hp.coprime_iff_not_dvd.2 (outside j (by omega))).pow_left _
  exact (not_le_of_gt (hbig n hn)) (small (by omega) ha)

private theorem term_of_mem {m n : ℕ} (h : m ∈ placed n) : ∃ j, term j = m := by
  obtain ⟨j,hj,e⟩ := Array.mem_iff_getElem.mp h
  refine ⟨j,?_⟩
  have x := entry (n:=n) (j:=j) (by simpa [size] using hj)
  rw [getElem!_pos (placed n) j hj] at x
  exact x.symm.trans e

private theorem joint_windows_of_coverage
    (h : ∀ m : ℕ, 1 < m → ∃ n, m ∈ placed n)
    (P : Finset ℕ) (hP : ∀ p∈P, Nat.Prime p) (B : ℕ) :
    ∃ n ≥ B, ∀ j<n, adjacent n j → ∀ p∈P, ¬p ∣ term j := by
  let M := (Finset.range B).sup term
  let v := (M+2)*∏ p ∈ P, p
  have hP' : 0 < ∏ p ∈ P, p := Finset.prod_pos fun p hp => (hP p hp).pos
  have hv : M<v := by dsimp [v];nlinarith
  have hv' : 1<v := by dsimp [v];nlinarith
  obtain ⟨n',hh⟩ := h v hv'
  obtain ⟨n,hn⟩ := term_of_mem hh
  have hn' : B≤n := by
    by_contra! hl
    have : term n ≤ M := Finset.le_sup (Finset.mem_range.mpr hl)
    omega
  refine ⟨n,hn',fun j hj ha p hp hd => ?_⟩
  have hc := (((good_iff n _).1 (good n)).2 j hj).2 ha
  have hdv : p ∣ term n := by
    rw [hn]
    exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun p : ℕ => p) hp) _
  exact ((hP p hp).coprime_iff_not_dvd.1 (Nat.Coprime.of_dvd_left hdv hc)) hd

private def avoids (P : Finset ℕ) : Prop :=
  ∀ B : ℕ, ∃ n ≥ B, ∀ j<n, adjacent n j → ∀ p∈P, ¬p ∣ term j

private theorem single_avoid {p : ℕ} (hp : p.Prime) : avoids {p} := by
  intro B
  let M := (Finset.range B).sup term
  obtain ⟨r,hr⟩ := appears_power hp (show 0<M+1 by omega)
  obtain ⟨n,hn⟩ := term_of_mem hr
  have hM : M+1 < p^(M+1) := Nat.lt_pow_self hp.one_lt
  have hlate : B≤n := by
    by_contra! h
    have : term n ≤ M := Finset.le_sup (Finset.mem_range.mpr h)
    omega
  refine ⟨n,hlate,fun j hj ha q hq => ?_⟩
  obtain rfl := Finset.mem_singleton.mp hq
  have hc := (((good_iff n _).1 (good n)).2 j hj).2 ha
  rw [hn] at hc
  exact hq_elim_aux hp hc
  where
    hq_elim_aux {q z m : ℕ} (hp : q.Prime) (h : (q^(m+1)).Coprime z) :
        ¬q ∣ z :=
      hp.coprime_iff_not_dvd.1 ((Nat.coprime_pow_left_iff (Nat.succ_pos _) _ _).1 h)

/-- Infinitely late cells whose earlier neighbors simultaneously avoid two specified primes. -/
def H1 : Prop := ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → p ≠ q → avoids {p,q}

/-- Extend simultaneous neighbor avoidance from at least two primes to one further prime. -/
def H2 : Prop := ∀ P : Finset ℕ, 2 ≤ P.card → (∀ p∈P, Nat.Prime p) → avoids P →
  ∀ q : ℕ, Nat.Prime q → q ∉ P → avoids (insert q P)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a257329.main := by
  intro hpair hext m hm
  have joint (P : Finset ℕ) (hP : ∀ p∈P, Nat.Prime p) : avoids P := by
    classical
    induction P using Finset.induction_on with
    | empty => exact fun B => ⟨B,le_rfl,by simp⟩
    | @insert a P ha ih =>
      have hp := hP a (Finset.mem_insert_self _ _)
      have hP' : ∀ p∈P, Nat.Prime p := fun p h => hP p (Finset.mem_insert_of_mem h)
      by_cases h0 : P=∅
      · subst P;simpa using single_avoid hp
      by_cases h1 : P.card=1
      · obtain ⟨b,rfl⟩ := Finset.card_eq_one.mp h1
        exact hpair a b hp (hP' b (by simp)) (by simpa using ha)
      · exact hext P (by have := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr h0);omega)
          hP' (ih hP') a hp ha
  by_cases hpow : IsPrimePow m
  · obtain ⟨p,k,hp,hk,rfl⟩ := (isPrimePow_nat_iff m).1 hpow
    exact appears_power hp hk
  · obtain ⟨B,hB,hlarge⟩ := big_after m
    obtain ⟨n,hn,hwindow⟩ := joint m.primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp) B
    by_contra habsent
    have hv : allowed (placed n) m = true := by
      refine (good_iff n m).2 ⟨hm,fun j hj => ⟨missing_ne habsent j,fun hadj => ?_⟩⟩
      apply Nat.coprime_of_dvd
      intro p hp hpm
      exact hwindow j hj hadj p (hp.mem_primeFactors hpm (by omega))
    exact (not_le_of_gt (hlarge n hn)) (small (by omega) hv)

end OMA.R_oeis_a257329_R1
