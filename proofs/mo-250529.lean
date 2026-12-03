import OMAStatements.S_mo_250529

open OMA.S_mo_250529

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_250529.main) := by
  intro h
  specialize h 4 2 2 (fun n => if n = 4 then 1 else 0) 0 (by norm_num) (by norm_num) (by norm_num)
  have h₀ : natsIn 4 (2*4) = {4,5,6,7,8} := by
    ext n
    simp only [natsIn, (by norm_num : (2:ℝ)*4=8), (show (8:ℝ) = (8:ℕ) by norm_num), Nat.floor_natCast,
      Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
    norm_cast
    omega
  have hp : primesIn 2 2 = {2} := by
    ext n
    simp only [primesIn, (show (2:ℝ) = (2:ℕ) by norm_num), Nat.floor_natCast,
      Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
    norm_cast
    constructor
    · omega
    · rintro rfl
      norm_num
  have h₁ : natsIn (4 / ((2:ℕ):ℝ)) (2 * 4 / ((2:ℕ):ℝ)) = {2,3,4} := by
    norm_num
    ext n
    simp only [natsIn, (show (4:ℝ) = (4:ℕ) by norm_num), Nat.floor_natCast,
      Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
    norm_cast
    omega
  simp only [h₀,hp,Finset.sum_singleton,h₁,Complex.cpow_zero, div_one] at h
  norm_num [Finset.sum_insert, Finset.filter_insert, Finset.filter_singleton, Finset.prod_singleton,
    Nat.coprime_iff_gcd_eq_one] at h
