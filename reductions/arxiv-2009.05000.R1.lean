import OMAStatements.S_arxiv_2009_05000

/-! Sparse grid reduction. For t = log(log² x / y), sample only squares
clipped at log log x. Extend the normalized count beyond this endpoint
by a factor (log log x)/t so the count stays antitone and its product
with t remains constant there. Consecutive squares have ratio tending to one. -/
namespace OMA.R_arxiv_2009_05000_R1
open OMA.S_arxiv_2009_05000 Filter Topology Real

theorem squareRatio (a : ℝ → ℝ) (ha : Tendsto a atTop atTop) :
    Tendsto (fun x => (a x + 1)^2 / (a x)^2) atTop (𝓝 1) := by
  have h := (tendsto_const_nhds (x := (1 : ℝ))).add ha.inv_tendsto_atTop
  have h' := h.pow 2
  norm_num at h'
  refine h'.congr' ?_
  filter_upwards [ha.eventually (eventually_gt_atTop 0)] with x hx
  field_simp



theorem gridTransfer (F : ℝ → ℝ → ℝ)
    (hm : ∀ᶠ x in atTop, Antitone (F x))
    (hs : ∀ n : ℝ → ℕ, Tendsto n atTop atTop →
      Tendsto (fun x => F x ((n x : ℝ)^2) * (n x : ℝ)^2) atTop (𝓝 1))
    (t : ℝ → ℝ) (ht : Tendsto t atTop atTop) :
    Tendsto (fun x => F x (t x) * t x) atTop (𝓝 1) := by
  let n := fun x => ⌊√(t x)⌋₊
  have hn : Tendsto n atTop atTop :=
    tendsto_nat_floor_atTop.comp (tendsto_sqrt_atTop.comp ht)
  have ha : Tendsto (fun x => (n x : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hn
  have hr := squareRatio _ ha
  have hU := (hs n hn).mul hr
  have hL := (hs (fun x => n x + 1) (tendsto_add_atTop_nat 1 |>.comp hn)).div hr one_ne_zero
  simp only [one_mul, div_one, Nat.cast_add, Nat.cast_one] at hL hU
  have hb : ∀ᶠ x in atTop, (n x : ℝ)^2 ≤ t x ∧ t x ≤ ((n x : ℝ)+1)^2 := by
    filter_upwards [ht.eventually (eventually_ge_atTop 0)] with x hx
    have h := Real.sq_sqrt hx
    constructor
    · exact (pow_le_pow_left₀ (by positivity : 0 ≤ (n x : ℝ))
        (Nat.floor_le (Real.sqrt_nonneg (t x))) 2).trans h.le
    · exact h.ge.trans (pow_le_pow_left₀ (Real.sqrt_nonneg _) (Nat.lt_floor_add_one _).le 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hL hU ?_ ?_
  · filter_upwards [hb, hm, ha.eventually (eventually_gt_atTop 0),
      hL.eventually (lt_mem_nhds (by norm_num : (0:ℝ) < 1))] with x hx hmono hn' hp
    have he : F x ((↑(n x)+1)^2) * ((↑(n x)+1)^2) /
        (((↑(n x)+1)^2) / (n x : ℝ)^2) = F x ((↑(n x)+1)^2) * (n x : ℝ)^2 := by
      field_simp
    simp only [Pi.div_apply] at hp ⊢
    rw [he] at hp ⊢
    exact mul_le_mul (hmono hx.2) hx.1 (sq_nonneg _)
      ((nonneg_of_mul_nonneg_left hp.le (by positivity)).trans (hmono hx.2))
  · filter_upwards [hb, hm, ha.eventually (eventually_gt_atTop 0),
      (hs n hn).eventually (lt_mem_nhds (by norm_num : (0:ℝ) < 1))] with x hx hmono hn' hp
    convert mul_le_mul (hmono hx.1) hx.2 ((sq_nonneg _).trans hx.1)
      (nonneg_of_mul_nonneg_left hp.le (by positivity)) using 1
    field_simp


theorem clippedTransfer (F : ℝ → ℝ → ℝ) (b : ℝ → ℝ)
    (hb : Tendsto b atTop atTop)
    (hm : ∀ᶠ x in atTop, Antitone (F x) ∧ ∀ t, 0 ≤ F x t)
    (hs : ∀ n : ℝ → ℕ, Tendsto n atTop atTop →
      Tendsto (fun x => let z := min (b x) ((n x : ℝ)^2); F x z * z) atTop (𝓝 1))
    (t : ℝ → ℝ) (ht : Tendsto t atTop atTop) (hle : t ≤ᶠ[atTop] b) :
    Tendsto (fun x => F x (t x) * t x) atTop (𝓝 1) := by
  let G := fun x s => F x (min (b x) s) * min 1 (b x / max 1 s)
  have eq : ∀ x s, 1 ≤ s → G x s * s = F x (min (b x) s) * min (b x) s := by
    intro x s h
    dsimp [G]
    rw [max_eq_right h, mul_assoc, min_mul_of_nonneg _ _ (by linarith : 0 ≤ s),
      one_mul, div_mul_cancel₀ _ (by linarith : s ≠ 0), min_comm s]
  have mono : ∀ᶠ x in atTop, Antitone (G x) := by
    filter_upwards [hm, hb.eventually (eventually_ge_atTop 0)] with x hf hx
    intro u v huv
    exact mul_le_mul (hf.1 (min_le_min le_rfl huv))
      (min_le_min le_rfl (div_le_div_of_nonneg_left hx
        (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) (max_le_max le_rfl huv)))
      (by positivity) (hf.2 _)
  have sq : ∀ n : ℝ → ℕ, Tendsto n atTop atTop →
      Tendsto (fun x => G x ((n x : ℝ)^2) * (n x : ℝ)^2) atTop (𝓝 1) := by
    intro n hn
    refine (hs n hn).congr' ?_
    filter_upwards [hn.eventually (eventually_ge_atTop 1)] with x hx
    exact (eq _ _ (one_le_pow₀ (by exact_mod_cast hx))).symm
  refine (gridTransfer G mono sq t ht).congr' ?_
  filter_upwards [hle, ht.eventually (eventually_ge_atTop 1)] with x hx h
  rw [eq x _ h, min_eq_right hx]

theorem primeMono (x : ℝ) (hx : 0 < x) : Monotone (maxPrimeCount x) := by
  intro u v huv
  let T := Set.Iic ⌊2*x+v⌋₊
  have fin : T.Finite := Set.finite_Iic _
  have sub (a : ℝ) (ha : a ≤ 2*x) :
      {p : ℕ | p.Prime ∧ a < (p : ℝ) ∧ (p : ℝ) ≤ a + v} ⊆ T := by
    intro p hp
    exact Nat.le_floor (hp.2.2.trans (add_le_add_left ha _))
  unfold maxPrimeCount
  apply csSup_le
  · exact ⟨_,2*x,by linarith,le_rfl,rfl⟩
  rintro k ⟨a,h,h',rfl⟩
  refine le_trans (Set.ncard_le_ncard ?_ (fin.subset (sub a h'))) (le_csSup ?_ ⟨a,h,h',rfl⟩)
  · intro p hp
    exact ⟨hp.1,hp.2.1,hp.2.2.trans (by linarith)⟩
  · refine ⟨T.ncard, ?_⟩
    rintro k ⟨b,_,hb,rfl⟩
    exact Set.ncard_le_ncard (sub b hb) fin

def H1 : Prop := ∀ n : ℝ → ℕ, Tendsto n atTop atTop →
  ∀ c : ℝ, c < 1 → ∀ᶠ x in atTop,
    let z := min (log (log x)) ((n x : ℝ)^2)
    let y := (log x)^2 / exp z
    c < (maxPrimeCount x y : ℝ) / log x * z

def H2 : Prop := ∀ n : ℝ → ℕ, Tendsto n atTop atTop →
  ∀ c : ℝ, 1 < c → ∀ᶠ x in atTop,
    let z := min (log (log x)) ((n x : ℝ)^2)
    let y := (log x)^2 / exp z
    (maxPrimeCount x y : ℝ) / log x * z < c

theorem transfer (h₁ : H1) (h₂ : H2) (y : ℝ → ℝ)
    (hy : ∀ᶠ x in atTop, log x ≤ y x)
    (hy' : Tendsto (fun x => y x / (log x)^2) atTop (𝓝 0)) :
    Tendsto (fun x => (maxPrimeCount x (y x) : ℝ) * log ((log x)^2 / y x) /
      log x) atTop (𝓝 1) := by
  let t := fun x => log ((log x)^2 / y x)
  let F := fun x z => (maxPrimeCount x ((log x)^2 / exp z) : ℝ) / log x
  have pos := tendsto_log_atTop.eventually (eventually_gt_atTop 0)
  have hp : Tendsto (fun x => y x / (log x)^2) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hy', ?_⟩
    filter_upwards [hy,pos] with x h h'
    exact div_pos (h'.trans_le h) (sq_pos_of_pos h')
  have ht : Tendsto t atTop atTop := by
    simpa [Function.comp_def,t] using tendsto_log_atTop.comp hp.inv_tendsto_nhdsGT_zero
  have hb : t ≤ᶠ[atTop] (fun x => log (log x)) := by
    filter_upwards [hy,pos] with x h h'
    exact log_le_log (div_pos (sq_pos_of_pos h') (h'.trans_le h))
      ((div_le_iff₀ (h'.trans_le h)).mpr (by rw [sq]; exact mul_le_mul_of_nonneg_left h h'.le))
  have hm : ∀ᶠ x in atTop, Antitone (F x) ∧ ∀ z, 0 ≤ F x z := by
    filter_upwards [pos, eventually_gt_atTop (0:ℝ)] with x h hx
    refine ⟨?_, fun z => div_nonneg (Nat.cast_nonneg _) h.le⟩
    intro u v huv
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (primeMono x hx
      (div_le_div_of_nonneg_left (sq_nonneg _) (exp_pos _) (exp_le_exp.mpr huv)))) h.le
  refine (clippedTransfer F _ (tendsto_log_atTop.comp tendsto_log_atTop) hm
    (fun n hn => tendsto_order.mpr ⟨h₁ n hn, h₂ n hn⟩) t ht hb).congr' ?_
  filter_upwards [hy,pos] with x h h'
  dsimp [F,t]
  rw [exp_log (div_pos (sq_pos_of_pos h') (h'.trans_le h)),
    div_div_cancel₀ (ne_of_gt (sq_pos_of_pos h')), div_mul_eq_mul_div]

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2009_05000.main := transfer

end OMA.R_arxiv_2009_05000_R1
