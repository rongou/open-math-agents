import OMAStatements.S_mo_89035

/-!
Alexander Chervov's structured closest-vector question, and the two examples
proved in #176540 (desk note #919329). We classify the entire line through
the first column of each example. Its attainable real scales are precisely
the dense group ℤ + ℤt. For the circulant, summing the first three rows
recovers the scale with integral coefficients in the basis 1,t.
-/

open Matrix Finset OMA.S_mo_89035

private abbrev scales := AddSubgroup.closure ({t, 1} : Set ℝ)

private lemma mem_scales (c : ℝ) :
    c ∈ scales ↔ ∃ a b : ℤ, (a:ℝ) + b*t = c := by
  simp only [scales, AddSubgroup.mem_closure_pair, zsmul_eq_mul, mul_one]
  exact ⟨fun ⟨b,a,h⟩ => ⟨a,b,(add_comm ..).trans h⟩,
         fun ⟨a,b,h⟩ => ⟨b,a,(add_comm ..).trans h⟩⟩

private lemma irr : Irrational t := by
  simpa [t] using (((by decide : Nat.Prime 5).irrational_sqrt).sub_ratCast 1).div_ratCast
    (by norm_num : (2:ℚ) ≠ 0)

private lemma third : (1/3 : ℝ) ∉ scales := by
  rintro h
  obtain ⟨a,b,e⟩ := (mem_scales _).mp h
  by_cases hb : b = 0
  · subst b
    have : (3:ℝ)*a = 1 := by linarith
    have : 3*a = 1 := by exact_mod_cast this
    omega
  · apply irr.ne_rat (((1:ℚ)/3-a)/b)
    push_cast
    apply (eq_div_iff (by exact_mod_cast hb)).2
    linarith

private def Axis {n} (H : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) :=
  ∀ c : ℝ, (∃ I, ∀ i, imageInt H I i = c * H i 0) ↔ c ∈ scales

private lemma density {n} {H : Matrix (Fin (n+1)) (Fin (n+1)) ℝ} (h : Axis H)
    (c : ℝ) : unattained H (fun i => c * H i 0) ↔ c ∉ scales := by
  constructor
  · rintro ⟨hp,-⟩ hc
    obtain ⟨I,hI⟩ := (h c).2 hc
    simpa [err,hI] using hp I
  · intro hc
    constructor
    · intro I
      have hn : ¬ ∀ i, imageInt H I i = c * H i 0 := fun hi => hc ((h c).1 ⟨I,hi⟩)
      obtain ⟨i,hi⟩ := not_forall.mp hn
      exact sum_pos' (fun _ _ => sq_nonneg _) ⟨i,mem_univ _,sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm hi))⟩
    · intro ε he
      let f (x : ℝ) := ∑ i, (c * H i 0 - x * H i 0)^2
      have hd : Dense (scales : Set ℝ) := dense_addSubgroupClosure_pair_iff.mpr (by simpa using irr)
      have hf : Continuous f := by dsimp [f]; fun_prop
      obtain ⟨x,hx,he'⟩ := hd.exists_mem_open (isOpen_lt hf continuous_const)
        ⟨c,by simpa [f] using he⟩
      obtain ⟨I,hI⟩ := (h x).2 hx
      exact ⟨I,by simpa only [err,hI] using (show f x < ε from he')⟩

private lemma toe_axis : Axis toe := by
  intro c
  rw [mem_scales]
  constructor
  · rintro ⟨I,h⟩
    exact ⟨I 0,I 1,by simpa [imageInt,toe,mulVec,dotProduct,Fin.sum_univ_two,mul_comm] using h 1⟩
  · rintro ⟨a,b,rfl⟩
    refine ⟨![a,b],fun i => ?_⟩
    fin_cases i <;> simp [imageInt,toe,mulVec,dotProduct,Fin.sum_univ_two] <;> ring

private lemma circ_axis : Axis circ := by
  have hm : circ = !![2,t,-1-t,-1-t,t; t,2,t,-1-t,-1-t; -1-t,t,2,t,-1-t;
    -1-t,-1-t,t,2,t; t,-1-t,-1-t,t,2] := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  intro c
  rw [mem_scales]
  constructor
  · rintro ⟨I,h⟩
    refine ⟨I 0+2*I 1+I 2-2*I 3-2*I 4,2*I 1-I 3-I 4,?_⟩
    have hsum := congrArg (fun z : Fin 5 → ℝ => z 0+z 1+z 2) (funext h)
    norm_num [imageInt,hm,mulVec,dotProduct,Fin.sum_univ_succ,cons_val_two,vecHead,vecTail] at hsum
    simp only [show (2 : Fin 3).succ.succ = (4 : Fin 5) from rfl,
      show (2 : Fin 4).succ = (3 : Fin 5) from rfl] at hsum
    push_cast
    linear_combination hsum
  · rintro ⟨a,b,rfl⟩
    have ht : t^2 = 1-t := by unfold t; nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]
    refine ⟨![a,b,0,0,b],fun i => ?_⟩
    fin_cases i <;> norm_num [imageInt,hm,mulVec,dotProduct,Fin.sum_univ_succ] <;>
      nlinarith only [congrArg (fun z : ℝ => (b:ℝ)*z) ht]

theorem OMA.solution : type_of% @OMA.S_mo_89035.main := by
  refine ⟨?_,?_,?_⟩
  · intro i j k l; fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> norm_num [toe]
  all_goals unfold target
  · simpa [div_eq_mul_inv,mul_comm] using (density toe_axis _).2 third
  · simpa [div_eq_mul_inv,mul_comm] using (density circ_axis _).2 third
