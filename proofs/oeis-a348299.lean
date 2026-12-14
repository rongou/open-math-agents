import OMAStatements.S_oeis_a348299

/-! # Zeros of the signed Beatty walk
The run decomposition is also used in the first published solution to the
2020 Putnam problem B6 (Kedlaya's Putnam archive, 2020s.pdf). We use the
exact endpoint identity to lift zeros and to descend modulo four.
-/
namespace OMA.A348299
open OMA.S_oeis_a348299
noncomputable def alpha : ℝ := Real.sqrt 2 - 1
noncomputable def f (n : ℕ) := ⌊(n:ℝ)*alpha⌋₊
noncomputable def b (j : ℕ) := 2*j+f j

theorem alpha_bounds : 0 < alpha ∧ 2*alpha < 1 := by
  have s := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have h := Real.sqrt_nonneg (2:ℝ)
  unfold alpha
  constructor <;> nlinarith

theorem hf0 : f 0 = 0 := by simp [f]

theorem step (n : ℕ) : f (n+1)=f n ∨ f (n+1)=f n+1 := by
  have ha := alpha_bounds
  have lo := Nat.floor_le (show 0 ≤ (n:ℝ)*alpha by exact mul_nonneg (by positivity) ha.1.le)
  have hi := Nat.lt_floor_add_one ((n:ℝ)*alpha)
  have lo' := Nat.floor_le (show 0 ≤ ((n+1:ℕ):ℝ)*alpha by exact mul_nonneg (by positivity) ha.1.le)
  have hi' := Nat.lt_floor_add_one (((n+1:ℕ):ℝ)*alpha)
  push_cast at lo' hi'
  have h₁ : (⌊(n:ℝ)*alpha⌋₊:ℝ) < ⌊((n:ℝ)+1)*alpha⌋₊ + 1 := by nlinarith
  have h₂ : (⌊((n:ℝ)+1)*alpha⌋₊:ℝ) < ⌊(n:ℝ)*alpha⌋₊ + 2 := by nlinarith
  unfold f
  norm_cast at h₁ h₂
  omega

theorem cut (n j : ℕ) (hj : 0<j) : f n < j ↔ n ≤ b j := by
  have ha := alpha_bounds.1
  have irr : Irrational alpha := by simpa [alpha] using irrational_sqrt_two.sub_natCast 1
  have ne : (n:ℝ)*alpha ≠ j := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simpa using (Nat.cast_ne_zero.mpr hj.ne' : (j:ℝ) ≠ 0).symm
    · have h := irrational_natCast_mul_iff.mpr ⟨hn.ne', irr⟩
      simpa using h.ne_rat (j:ℚ)
  have inv : alpha * (2+alpha) = 1 := by
    unfold alpha
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
  have hB : b j = ⌊(j:ℝ)*(2+alpha)⌋₊ := by
    rw [mul_add, mul_comm (j:ℝ) 2, add_comm, ← Nat.cast_ofNat (n:=2) (R:=ℝ), ← Nat.cast_mul,
      Nat.floor_add_natCast (by positivity : 0≤(j:ℝ)*alpha)]
    simp [b,f,add_comm]
  rw [hB, Nat.le_floor_iff (by positivity), f, Nat.floor_lt (by positivity)]
  calc
    (n:ℝ)*alpha < j ↔ (n:ℝ)*alpha ≤ j := ⟨le_of_lt,fun h => lt_of_le_of_ne h ne⟩
    _ ↔ (n:ℝ) ≤ j*(2+alpha) := by
      have eq : ((j:ℝ)*(2+alpha))*alpha=j := by linear_combination (j:ℝ)*inv
      constructor
      · intro hn
        exact (mul_le_mul_iff_left₀ ha).mp (show (n:ℝ)*alpha ≤ ((j:ℝ)*(2+alpha))*alpha by rwa [eq])
      · intro hn
        simpa only [eq] using mul_le_mul_of_nonneg_right hn ha.le
theorem covers (m : ℕ) : ∃ r, 0 < r ∧ f (2*r) = m := by
  have ha := alpha_bounds
  have hα := ha.1.le
  have hpos : 0 < 2*alpha := by linarith [ha.1]
  let t := ⌊(m:ℝ)/(2*alpha)⌋₊
  have h₁ := (le_div_iff₀ hpos).mp (Nat.floor_le (a:=(m:ℝ)/(2*alpha)) (by positivity))
  have h₂ := (div_lt_iff₀ hpos).mp (Nat.lt_floor_add_one ((m:ℝ)/(2*alpha)))
  refine ⟨t+1,by omega, (Nat.floor_eq_iff (by positivity : 0 ≤ (↑(2*(t+1)):ℝ)*alpha)).mpr ?_⟩
  change (t:ℝ)*(2*alpha) ≤ m at h₁
  change (m:ℝ) < (t+1)*(2*alpha) at h₂
  push_cast
  constructor <;> nlinarith [ha.2]


/-- The walk follows a line of slope `(-1)^j` throughout block `j`. -/
theorem recP (n : ℕ) : P (n+1)=P n+(-1)^f (n+1) := by
  have sets : Finset.Icc 1 (n+1) = insert (n+1) (Finset.Icc 1 n) := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  unfold P
  rw [sets, Finset.sum_insert (by simp)]
  exact add_comm _ _
theorem hP0 : P 0=0 := by simp [P]
theorem hb (j : ℕ) : b j=2*j+f j := rfl
theorem block_linearity 
    
     (j n : ℕ)
    (hlo : b j ≤ n) (hhi : n ≤ b (j+1)) :
    P n = P (b j) + ((n-b j : ℕ) : ℤ)*(-1)^j := by
  have walk (t : ℕ) (ht : b j+t≤b (j+1)) :
      P (b j+t) = P (b j) + (t : ℤ)*(-1)^j := by
    induction t with
    | zero => simp
    | succ t ih =>
      have hi := (cut (b j+(t+1)) (j+1) (by omega)).mpr ht
      have lo : j ≤ f (b j+(t+1)) := by
        by_contra! h
        have := (cut (b j+(t+1)) j (by omega)).mp h
        omega
      have label : f (b j+t+1) = j := by rw [Nat.add_assoc]; omega
      rw [show b j+(t+1) = b j+t+1 by omega, recP, label, ih (by omega)]
      push_cast
      ring
  simpa only [Nat.add_sub_of_le hlo] using walk (n-b j) (by omega)

/-- At a block endpoint the walk is a smaller copy of itself, plus 2 at odd endpoints. -/
theorem endpoint_all  
    
    
    
     (j : ℕ) :
    P (b j) = P (f j) + (1-(-1 : ℤ)^j) := by
  induction j with
  | zero => simp [hb,hf0]
  | succ j ih =>
    have useBlock := block_linearity j (b (j+1))
    rcases step j with h | h
    · have len : b (j+1)=b j+2 := by rw [hb,hb,h]; omega
      have eq := useBlock (by omega) (le_refl _)
      rw [show b (j+1)-b j=2 by omega, ih] at eq
      rw [eq,h,pow_succ]
      push_cast
      ring
    · have len : b (j+1)=b j+3 := by rw [hb,hb,h]; omega
      have eq := useBlock (by omega) (le_refl _)
      rw [show b (j+1)-b j=3 by omega, ih] at eq
      have endp : b (f j+1)=j := by
        have hlow := (cut j (f j+1) (by omega)).mp (by omega)
        have hup : ¬j+1≤b (f j+1) := fun hu => by
          have := (cut (j+1) (f j+1) (by omega)).mpr hu
          omega
        omega
      have sign : (-1:ℤ)^j = (-1)^(f (f j+1)) := calc
        (-1:ℤ)^j = (-1)^(b (f j+1)) := by rw [endp]
        _ = _ := by rw [hb,pow_add,pow_mul]; norm_num
      rw [eq,h,recP,pow_succ,←sign]
      push_cast
      ring

theorem endpoint  
    
    
    
     (r : ℕ) :
    P (b (2*r)) = P (f (2*r)) := by
  simpa [pow_mul] using endpoint_all (2*r)


theorem finish  
    
    
    
     
     :
    Set.Infinite {m : ℕ | P m=0} ∧ ∀ m, P m=0 → 4 ∣ m := by
  have hEnd := endpoint
  have small (i : ℕ) : f i ≤ i := by
    induction i with
    | zero => simp [hf0]
    | succ i ih => rcases step i with h|h <;> omega
  have descend (n : ℕ) : 0≤P n ∧ (P n=0 → 4 ∣ n) := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hn : n=0
      · subst n; simp [hP0]
      let j := f n
      have hi : n≤b (j+1) := (cut n (j+1) (by omega)).mp (by dsimp [j]; omega)
      have lo : b j<n := by
        by_cases hj : j=0
        · simpa [hj,hb,hf0] using Nat.pos_of_ne_zero hn
        · by_contra! h
          have : f n<j := (cut n j (by omega)).mpr h
          exact (Nat.lt_irrefl _) this
      have here := block_linearity j n (by omega) hi
      have base := hb j
      let r := j/2
      by_cases evenj : j%2=0
      · have hj : j=2*r := by dsimp [r]; omega
        have e : P (b j)=P (f j) := hj ▸ hEnd r
        have pos := (ih (f j) (by omega)).1
        have sgn : (-1:ℤ)^j=1 := by rw [hj,pow_mul]; norm_num
        rw [e,sgn,mul_one] at here
        constructor <;> omega
      · have hj : j=2*r+1 := by dsimp [r]; omega
        have hj' : j+1=2*(r+1) := by omega
        have e : P (b (j+1))=P (f (j+1)) := hj' ▸ hEnd (r+1)
        have facts := ih (f (j+1)) (by have := small (j+1); omega)
        have right := block_linearity j (b (j+1)) (by omega) (le_refl _)
        have sgn : (-1:ℤ)^j = -1 := by rw [hj,pow_succ,pow_mul]; norm_num
        rw [sgn,mul_neg_one] at here
        rw [e,sgn,mul_neg_one] at right
        constructor
        · omega
        · intro hz
          have ends : n=b (j+1) ∧ P (f (j+1))=0 := by omega
          have d := facts.2 ends.2
          rw [ends.1,hb]; omega
  have many (k : ℕ) : ∃ z, k≤z ∧ P z=0 := by
    induction k with
    | zero => exact ⟨0,le_rfl,hP0⟩
    | succ k ih =>
      obtain ⟨z,hz,hv⟩ := ih
      obtain ⟨r,hr,he⟩ := covers z
      refine ⟨b (2*r), ?_, (hEnd r).trans (he ▸ hv)⟩
      rw [hb,he]; omega
  refine ⟨Set.infinite_of_forall_exists_gt ?_, fun m => (descend m).2⟩
  intro k
  obtain ⟨z,hz,hv⟩ := many (k+1)
  exact ⟨z,hv,by omega⟩

end OMA.A348299

theorem OMA.solution : type_of% @OMA.S_oeis_a348299.main := OMA.A348299.finish
