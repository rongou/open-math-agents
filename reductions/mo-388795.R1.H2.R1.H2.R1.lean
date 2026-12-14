import OMAReductions.R_mo_388795_R1_H2_R1

/-! Two exact length-18 tail obstructions using a shared (1140 : Nat) 1140. -/

namespace OMA.R_mo_388795_R1_H2_R1_H2_R1
open OMA.S_mo_388795
namespace BlockPrime

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
private theorem certified (n k : Nat) (hn : 2 ≤ n)
    (range : n < (2 + k*8192)^2)
    (table : ∀ b < k, (fun n b : Nat => (List.range 8192).all fun i => !(n % (2 + b*8192 + i) == 0)) n b = true) : n.Prime := by
  refine Nat.prime_def_le_sqrt.mpr ⟨hn, ?_⟩
  intro d hd hl divides
  let b := (d-2)/8192
  let i := (d-2)%8192
  have hb : b < k := by
    by_contra hh
    have low : 2 + k * 8192 ≤ d := by
      dsimp [b] at hh
      omega
    have hsq := Nat.pow_le_pow_left low 2
    have hh2 : d^2 ≤ n := by
      simpa [pow_two] using (Nat.le_sqrt.mp hl)
    omega
  have hi : i ∈ List.range 8192 := by
    apply List.mem_range.mpr
    exact Nat.mod_lt _ (by decide)
  have rep : 2 + b*8192 + i = d := by dsimp [b, i]; omega
  have hd' := (List.all_eq_true.mp (table b hb)) i hi
  simp [rep, Nat.mod_eq_zero_of_dvd divides] at hd'

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
private theorem p4440730163 : Nat.Prime 4440730163 := by
  apply certified 4440730163 9 (by decide) (by decide)
  intro b hb
  interval_cases b <;> decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
private theorem p4440447443 : Nat.Prime 4440447443 := by
  apply certified 4440447443 9 (by decide) (by decide)
  intro b hb
  interval_cases b <;> decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
private theorem p4439976263 : Nat.Prime 4439976263 := by
  apply certified 4439976263 9 (by decide) (by decide)
  intro b hb
  interval_cases b <;> decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
private theorem p4439693567 : Nat.Prime 4439693567 := by
  apply certified 4439693567 9 (by decide) (by decide)
  intro b hb
  interval_cases b <;> decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
private theorem p32507782673 : Nat.Prime 32507782673 := by
  apply certified 32507782673 23 (by decide) (by decide)
  intro b hb
  interval_cases b <;> decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
private theorem p32507017733 : Nat.Prime 32507017733 := by
  apply certified 32507017733 23 (by decide) (by decide)
  intro b hb
  interval_cases b <;> decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
private theorem p32505742853 : Nat.Prime 32505742853 := by
  apply certified 32505742853 23 (by decide) (by decide)
  intro b hb
  interval_cases b <;> decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
private theorem p32504977937 : Nat.Prime 32504977937 := by
  apply certified 32504977937 23 (by decide) (by decide)
  intro b hb
  interval_cases b <;> decide +kernel


end BlockPrime


set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
private theorem shortTable : ((List.range (1140 : Nat)).any ((fun widthResidue a : Nat => (fun n : Nat => Nat.gcd ((fun n : Nat => (n * (n - 1)) / 2 + 2) (n % (1140 : Nat))) 570 == 1) a && (fun n : Nat => Nat.gcd ((fun n : Nat => (n * (n - 1)) / 2 + 2) (n % (1140 : Nat))) 570 == 1) (a + widthResidue + (1140 : Nat) - 1) && decide (5 ≤ (fun a : Nat => List.length (List.filter (fun i => (fun n : Nat => Nat.gcd ((fun n : Nat => (n * (n - 1)) / 2 + 2) (n % (1140 : Nat))) 570 == 1) (a+i)) (List.range 18))) a) && decide (5 ≤ (fun a : Nat => List.length (List.filter (fun i => (fun n : Nat => Nat.gcd ((fun n : Nat => (n * (n - 1)) / 2 + 2) (n % (1140 : Nat))) 570 == 1) (a+i)) (List.range 18))) (a + widthResidue + (1140 : Nat) - 18))) 768)) = false := by
  decide +kernel


private theorem residue94248 : 94248 % (1140 : Nat) = 768 := by decide
private theorem residue254988 : 254988 % (1140 : Nat) = 768 := by decide

private theorem slot_congr {a b : Nat} (eq : a % (1140 : Nat) = b % (1140 : Nat)) :
    (fun n : Nat => Nat.gcd ((fun n : Nat => (n * (n - 1)) / 2 + 2) (n % (1140 : Nat))) 570 == 1) a = (fun n : Nat => Nat.gcd ((fun n : Nat => (n * (n - 1)) / 2 + 2) (n % (1140 : Nat))) 570 == 1) b := by
  change (Nat.gcd ((fun n : Nat => (n * (n - 1)) / 2 + 2) (a % (1140 : Nat))) 570 == 1) = (Nat.gcd ((fun n : Nat => (n * (n - 1)) / 2 + 2) (b % (1140 : Nat))) 570 == 1)
  rw [eq]

private theorem capacity_congr {a b : Nat} (eq : a % (1140 : Nat) = b % (1140 : Nat)) :
    (fun a : Nat => List.length (List.filter (fun i => (fun n : Nat => Nat.gcd ((fun n : Nat => (n * (n - 1)) / 2 + 2) (n % (1140 : Nat))) 570 == 1) (a+i)) (List.range 18))) a = (fun a : Nat => List.length (List.filter (fun i => (fun n : Nat => Nat.gcd ((fun n : Nat => (n * (n - 1)) / 2 + 2) (n % (1140 : Nat))) 570 == 1) (a+i)) (List.range 18))) b := by
  dsimp only
  congr 1
  apply List.filter_congr
  intro i _
  apply slot_congr
  rw [← Nat.mod_add_mod a (1140 : Nat) i, ← Nat.mod_add_mod b (1140 : Nat) i, eq]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
/-- At these widths, the two length-18 ends cannot both have five slots after
the endpoint and divisibility checks. -/
private theorem liftObstruction {u r : Nat}
    (width : u % (1140 : Nat) = r) (hu : 18 ≤ u)
    (certificate : ((List.range (1140 : Nat)).any ((fun widthResidue a : Nat => (fun n : Nat => Nat.gcd ((fun n : Nat => (n * (n - 1)) / 2 + 2) (n % (1140 : Nat))) 570 == 1) a && (fun n : Nat => Nat.gcd ((fun n : Nat => (n * (n - 1)) / 2 + 2) (n % (1140 : Nat))) 570 == 1) (a + widthResidue + (1140 : Nat) - 1) && decide (5 ≤ (fun a : Nat => List.length (List.filter (fun i => (fun n : Nat => Nat.gcd ((fun n : Nat => (n * (n - 1)) / 2 + 2) (n % (1140 : Nat))) 570 == 1) (a+i)) (List.range 18))) a) && decide (5 ≤ (fun a : Nat => List.length (List.filter (fun i => (fun n : Nat => Nat.gcd ((fun n : Nat => (n * (n - 1)) / 2 + 2) (n % (1140 : Nat))) 570 == 1) (a+i)) (List.range 18))) (a + widthResidue + (1140 : Nat) - 18))) r)) = false)
    (a : Nat) :
    ¬ ((fun n : Nat => Nat.gcd ((fun n : Nat => (n * (n - 1)) / 2 + 2) (n % (1140 : Nat))) 570 == 1) a = true ∧ (fun n : Nat => Nat.gcd ((fun n : Nat => (n * (n - 1)) / 2 + 2) (n % (1140 : Nat))) 570 == 1) (a + u - 1) = true ∧
      5 ≤ (fun a : Nat => List.length (List.filter (fun i => (fun n : Nat => Nat.gcd ((fun n : Nat => (n * (n - 1)) / 2 + 2) (n % (1140 : Nat))) 570 == 1) (a+i)) (List.range 18))) a ∧ 5 ≤ (fun a : Nat => List.length (List.filter (fun i => (fun n : Nat => Nat.gcd ((fun n : Nat => (n * (n - 1)) / 2 + 2) (n % (1140 : Nat))) 570 == 1) (a+i)) (List.range 18))) (a + u - 18)) := by
  rintro ⟨h₀,h₁,h₂,h₃⟩
  let w := a % (1140 : Nat)
  have hw : w ∈ List.range (1140 : Nat) := List.mem_range.mpr (Nat.mod_lt _ (by decide))
  have hh : a % (1140 : Nat) = w % (1140 : Nat) := by simp [w]
  have he : (a + u - 1) % (1140 : Nat) = (w + r + (1140 : Nat) - 1) % (1140 : Nat) := by
    dsimp [w] at *
    omega
  have ht : (a + u - 18) % (1140 : Nat) = (w + r + (1140 : Nat) - 18) % (1140 : Nat) := by
    dsimp [w] at *
    omega
  apply (List.any_eq_false.mp certificate) w hw
  have g₀ : (fun n : Nat => Nat.gcd ((fun n : Nat => (n * (n - 1)) / 2 + 2) (n % (1140 : Nat))) 570 == 1) w = true := (slot_congr hh).symm.trans h₀
  have g₁ : (fun n : Nat => Nat.gcd ((fun n : Nat => (n * (n - 1)) / 2 + 2) (n % (1140 : Nat))) 570 == 1) (w + r + (1140 : Nat) - 1) = true := (slot_congr he).symm.trans h₁
  have g₂ : 5 ≤ (fun a : Nat => List.length (List.filter (fun i => (fun n : Nat => Nat.gcd ((fun n : Nat => (n * (n - 1)) / 2 + 2) (n % (1140 : Nat))) 570 == 1) (a+i)) (List.range 18))) w := (capacity_congr hh) ▸ h₂
  have g₃ : 5 ≤ (fun a : Nat => List.length (List.filter (fun i => (fun n : Nat => Nat.gcd ((fun n : Nat => (n * (n - 1)) / 2 + 2) (n % (1140 : Nat))) 570 == 1) (a+i)) (List.range 18))) (w + r + (1140 : Nat) - 18) := (capacity_congr ht) ▸ h₃
  change ((fun n : Nat => Nat.gcd ((fun n : Nat => (n * (n - 1)) / 2 + 2) (n % (1140 : Nat))) 570 == 1) w && (fun n : Nat => Nat.gcd ((fun n : Nat => (n * (n - 1)) / 2 + 2) (n % (1140 : Nat))) 570 == 1) (w+r+(1140 : Nat)-1) && decide (5 ≤ (fun a : Nat => List.length (List.filter (fun i => (fun n : Nat => Nat.gcd ((fun n : Nat => (n * (n - 1)) / 2 + 2) (n % (1140 : Nat))) 570 == 1) (a+i)) (List.range 18))) w) &&
    decide (5 ≤ (fun a : Nat => List.length (List.filter (fun i => (fun n : Nat => Nat.gcd ((fun n : Nat => (n * (n - 1)) / 2 + 2) (n % (1140 : Nat))) 570 == 1) (a+i)) (List.range 18))) (w+r+(1140 : Nat)-18))) = true
  simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨⟨⟨g₀, g₁⟩, g₂⟩, g₃⟩


set_option maxRecDepth 50000 in
section
private theorem step_pos (a : Nat) (positive : 1 ≤ a) :
    (fun n : Nat => (n * (n - 1)) / 2 + 2) (a + 1140) = (fun n : Nat => (n * (n - 1)) / 2 + 2) a + (2*a + 1139)*570 := by
  have h₁ : a + 1140 - 1 = (a-1)+1140 := by omega
  have h₂ : (a+1140)*((a-1)+1140) =
      a * (a-1) + (2*a + 1139)*570*2 := by
    simp only [Nat.mul_add, Nat.add_mul]
    omega
  dsimp only
  rw [h₁,h₂,Nat.add_mul_div_right _ _ (by decide : 0 < 2)]
  omega

private theorem step (a : Nat) :
    (fun n : Nat => (n * (n - 1)) / 2 + 2) (a + 1140) % 570 = (fun n : Nat => (n * (n - 1)) / 2 + 2) a % 570 := by
  by_cases h : 1 ≤ a
  · rw [step_pos _ h, Nat.add_mul_mod_self_right]
  · have : a = 0 := by omega
    subst a
    decide

private theorem normalize (a : Nat) :
    (fun n : Nat => (n * (n - 1)) / 2 + 2) a % 570 = (fun n : Nat => (n * (n - 1)) / 2 + 2) (a % 1140) % 570 := by
  induction a using Nat.strongRecOn with
  | ind a ih =>
    by_cases ha : a < 1140
    · rw [Nat.mod_eq_of_lt ha]
    · have hr : a = (a - 1140) + 1140 := by omega
      calc
        (fun n : Nat => (n * (n - 1)) / 2 + 2) a % 570 = (fun n : Nat => (n * (n - 1)) / 2 + 2) (a - 1140) % 570 := by
          exact (congrArg (fun n => (fun n : Nat => (n * (n - 1)) / 2 + 2) n % 570) hr).trans (step _)
        _ = (fun n : Nat => (n * (n - 1)) / 2 + 2) ((a - 1140) % 1140) % 570 := ih _ (by omega)
        _ = (fun n : Nat => (n * (n - 1)) / 2 + 2) (a % 1140) % 570 := by
          rw [← Nat.mod_eq_sub_mod (by omega : a ≥ 1140)]


private theorem slot_exact (a : Nat) : (fun n : Nat => Nat.gcd ((fun n : Nat => (n * (n - 1)) / 2 + 2) (n % (1140 : Nat))) 570 == 1) a = (Nat.gcd ((fun n : Nat => (n * (n - 1)) / 2 + 2) a) 570 == 1) := by
  have eq : Nat.gcd ((fun n : Nat => (n * (n - 1)) / 2 + 2) (a % 1140)) 570 = Nat.gcd ((fun n : Nat => (n * (n - 1)) / 2 + 2) a) 570 := by
    rw [Nat.gcd_comm _ 570, Nat.gcd_rec 570, ← normalize a]
    rw [← Nat.gcd_rec 570, Nat.gcd_comm 570]
  dsimp only
  rw [eq]
end


private theorem f_eq (n : Nat) : (fun n : Nat => (n * (n - 1)) / 2 + 2) n = (n ^ 2 - n + 4) / 2 := by
  dsimp only
  rw [Nat.mul_sub, Nat.mul_one, pow_two]
  omega

private theorem primeSlot {n : Nat} (hn : 142 ≤ n) (hp : ((fun n : Nat => (n * (n - 1)) / 2 + 2) n).Prime) :
    (fun n : Nat => Nat.gcd ((fun n : Nat => (n * (n - 1)) / 2 + 2) (n % (1140 : Nat))) 570 == 1) n = true := by
  have hm : 142 * 141 ≤ n * (n-1) := Nat.mul_le_mul hn (by omega)
  have large : 570 < (fun n : Nat => (n * (n - 1)) / 2 + 2) n := by
    dsimp only
    omega
  have cop : ((fun n : Nat => (n * (n - 1)) / 2 + 2) n).Coprime 570 := hp.coprime_iff_not_dvd.mpr
    (fun h => (not_le_of_gt large) (Nat.le_of_dvd (by decide) h))
  rw [slot_exact]
  exact beq_iff_eq.mpr cop

private theorem endSlot {n : Nat} (hn : 142 ≤ n) (hc : 0 < C n n) :
    (fun n : Nat => Nat.gcd ((fun n : Nat => (n * (n - 1)) / 2 + 2) (n % (1140 : Nat))) 570 == 1) n = true := by
  apply primeSlot hn
  obtain ⟨x,hx⟩ := Finset.card_pos.mp hc
  obtain ⟨hi,hp⟩ := Finset.mem_filter.mp hx
  obtain ⟨hlo,hhi⟩ := Finset.mem_Icc.mp hi
  have hx : x = n := by omega
  subst x
  rwa [f_eq]

private theorem bound18 (a : Nat) (ha : 142 ≤ a) :
    C a (a + 17) ≤ (fun a : Nat => List.length (List.filter (fun i => (fun n : Nat => Nat.gcd ((fun n : Nat => (n * (n - 1)) / 2 + 2) (n % (1140 : Nat))) 570 == 1) (a+i)) (List.range 18))) a := by
  let L := (List.range 18).filter (fun i => (fun n : Nat => Nat.gcd ((fun n : Nat => (n * (n - 1)) / 2 + 2) (n % (1140 : Nat))) 570 == 1) (a+i))
  have cardL : L.toFinset.card = (fun a : Nat => List.length (List.filter (fun i => (fun n : Nat => Nat.gcd ((fun n : Nat => (n * (n - 1)) / 2 + 2) (n % (1140 : Nat))) 570 == 1) (a+i)) (List.range 18))) a := by
    dsimp only
    exact List.toFinset_card_of_nodup ((List.nodup_range).filter _)
  rw [← cardL]
  apply Finset.card_le_card_of_injOn (fun n => n-a)
  · intro n hn
    obtain ⟨hi,hp⟩ := Finset.mem_filter.mp hn
    obtain ⟨lo,hi'⟩ := Finset.mem_Icc.mp hi
    have same : a + (n-a) = n := by omega
    apply List.mem_toFinset.mpr
    apply List.mem_filter.mpr
    refine ⟨List.mem_range.mpr (by change n-a < 18; omega), ?_⟩
    rw [same]
    apply primeSlot (ha.trans lo)
    rwa [f_eq]
  · intro n hn m hm eq
    have hn' := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
    have hm' := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
    dsimp only at eq
    omega

private theorem contradictStrict {u r v : Nat} (hu : 142 ≤ u) (hv : u ≤ v)
    (width : u % (1140 : Nat) = r)
    (cert : ((List.range (1140 : Nat)).any ((fun widthResidue a : Nat => (fun n : Nat => Nat.gcd ((fun n : Nat => (n * (n - 1)) / 2 + 2) (n % (1140 : Nat))) 570 == 1) a && (fun n : Nat => Nat.gcd ((fun n : Nat => (n * (n - 1)) / 2 + 2) (n % (1140 : Nat))) 570 == 1) (a + widthResidue + (1140 : Nat) - 1) && decide (5 ≤ (fun a : Nat => List.length (List.filter (fun i => (fun n : Nat => Nat.gcd ((fun n : Nat => (n * (n - 1)) / 2 + 2) (n % (1140 : Nat))) 570 == 1) (a+i)) (List.range 18))) a) && decide (5 ≤ (fun a : Nat => List.length (List.filter (fun i => (fun n : Nat => Nat.gcd ((fun n : Nat => (n * (n - 1)) / 2 + 2) (n % (1140 : Nat))) 570 == 1) (a+i)) (List.range 18))) (a + widthResidue + (1140 : Nat) - 18))) r)) = false)
    (orig : 4 ≤ C (u-17) u)
    (strict : ∀ d : Nat, 1 ≤ d → d ≤ u-49 →
      max (C (u-d+1) u) (C (v-d+1) v) < C (u+v-d+1) (u+v) ∧
      C (u-d+1) u < C (v+1) (v+d)) : False := by
  have s₁ := strict 1 (by omega) (by omega)
  have hr₁ : 0 < C (u+v) (u+v) := by
    have h : u+v-1+1 = u+v := by omega
    rw [h] at s₁
    omega
  have hl₁ : 0 < C (v+1) (v+1) := by omega
  have s₁₈ := strict 18 (by omega) (by omega)
  have eqOrig : u-18+1 = u-17 := by omega
  rw [eqOrig] at s₁₈
  have hl₁₈ : 5 ≤ C (v+1) (v+18) := by omega
  have hr₁₈ : 5 ≤ C (u+v-18+1) (u+v) := by omega
  have fl := bound18 (v+1) (by omega)
  have fr := bound18 (u+v-18+1) (by omega)
  have hfl : v+1+17 = v+18 := by omega
  have hfr : u+v-18+1+17 = u+v := by omega
  rw [hfl] at fl
  rw [hfr] at fr
  apply liftObstruction width (by omega) cert (v+1)
  refine ⟨endSlot (by omega) hl₁, ?_, hl₁₈.trans fl, ?_⟩
  · have he : v+1+u-1 = u+v := by omega
    rw [he]
    exact endSlot (by omega) hr₁
  · have he : v+1+u-18 = u+v-18+1 := by omega
    rw [he]
    exact hr₁₈.trans fr

private theorem base94248 : 4 ≤ C (94248-17) 94248 := by
  have h : ({94242,94239,94234,94231} : Finset Nat) ⊆
      ((Finset.Icc (94248-17) 94248).filter fun n => ((n^2-n+4)/2).Prime) := by
    intro n hn
    simp only [Finset.mem_insert, Finset.mem_singleton] at hn
    rcases hn with rfl|rfl|rfl|rfl
    · exact Finset.mem_filter.mpr ⟨by decide, BlockPrime.p4440730163⟩
    · exact Finset.mem_filter.mpr ⟨by decide, BlockPrime.p4440447443⟩
    · exact Finset.mem_filter.mpr ⟨by decide, BlockPrime.p4439976263⟩
    · exact Finset.mem_filter.mpr ⟨by decide, BlockPrime.p4439693567⟩
  exact (by decide : 4 ≤ ({94242,94239,94234,94231} : Finset Nat).card).trans
    (Finset.card_le_card h)

private theorem base254988 : 4 ≤ C (254988-17) 254988 := by
  have h : ({254982,254979,254974,254971} : Finset Nat) ⊆
      ((Finset.Icc (254988-17) 254988).filter fun n => ((n^2-n+4)/2).Prime) := by
    intro n hn
    simp only [Finset.mem_insert, Finset.mem_singleton] at hn
    rcases hn with rfl|rfl|rfl|rfl
    · exact Finset.mem_filter.mpr ⟨by decide, BlockPrime.p32507782673⟩
    · exact Finset.mem_filter.mpr ⟨by decide, BlockPrime.p32507017733⟩
    · exact Finset.mem_filter.mpr ⟨by decide, BlockPrime.p32505742853⟩
    · exact Finset.mem_filter.mpr ⟨by decide, BlockPrime.p32504977937⟩
  exact (by decide : 4 ≤ ({254982,254979,254974,254971} : Finset Nat).card).trans
    (Finset.card_le_card h)

private theorem exclude94248 {v : Nat} (hv : 94248 ≤ v)
    (strict : ∀ d : Nat, 1 ≤ d → d ≤ 94248-49 →
      max (C (94248-d+1) 94248) (C (v-d+1) v) < C (94248+v-d+1) (94248+v) ∧
      C (94248-d+1) 94248 < C (v+1) (v+d)) : False :=
  contradictStrict (by decide) hv residue94248 shortTable base94248 strict

private theorem exclude254988 {v : Nat} (hv : 254988 ≤ v)
    (strict : ∀ d : Nat, 1 ≤ d → d ≤ 254988-49 →
      max (C (254988-d+1) 254988) (C (v-d+1) v) < C (254988+v-d+1) (254988+v) ∧
      C (254988-d+1) 254988 < C (v+1) (v+d)) : False :=
  contradictStrict (by decide) hv residue254988 shortTable base254988 strict


/-- The residual bounded-width range, excluding the two certified cases. -/
def H1 : Prop :=
  ∀ u v : Nat, 50 ≤ u → u < 254988 → u ≠ 94248 → u ≤ v →
    u ∉ (({49, 67, 75, 79, 82, 83} : Finset Nat) ∪ Finset.Icc 51 64 ∪ Finset.Icc 70 72) → v ∉ (({49, 67, 75, 79, 82, 83} : Finset Nat) ∪ Finset.Icc 51 64 ∪ Finset.Icc 70 72) →
    (∀ d : Nat, 1 ≤ d → d ≤ u - 49 →
      max (C (u - d + 1) u) (C (v - d + 1) v) < C (u + v - d + 1) (u + v) ∧
      C (u - d + 1) u < C (v + 1) (v + d)) →
    C 1 (u + v) ≤ C 1 u + C 1 v

/-- The unbounded range above both certified widths. -/
def H2 : Prop :=
  ∀ u v : Nat, 254988 < u → u ≤ v →
    u ∉ (({49, 67, 75, 79, 82, 83} : Finset Nat) ∪ Finset.Icc 51 64 ∪ Finset.Icc 70 72) → v ∉ (({49, 67, 75, 79, 82, 83} : Finset Nat) ∪ Finset.Icc 51 64 ∪ Finset.Icc 70 72) →
    (∀ d : Nat, 1 ≤ d → d ≤ u - 49 →
      max (C (u - d + 1) u) (C (v - d + 1) v) < C (u + v - d + 1) (u + v) ∧
      C (u - d + 1) u < C (v + 1) (v + d)) →
    C 1 (u + v) ≤ C 1 u + C 1 v

theorem main : H1 → H2 → OMA.R_mo_388795_R1_H2_R1.H2 := by
  intro bounded unbounded u v hu hv wheelU wheelV strict
  by_cases first : u = 94248
  · subst u
    exact (exclude94248 hv strict).elim
  by_cases second : u = 254988
  · subst u
    exact (exclude254988 hv strict).elim
  by_cases small : u < 254988
  · exact bounded u v hu small first hv wheelU wheelV strict
  · exact unbounded u v (by omega) hv wheelU wheelV strict

end OMA.R_mo_388795_R1_H2_R1_H2_R1
