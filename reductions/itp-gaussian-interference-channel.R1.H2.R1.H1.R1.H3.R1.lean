import OMAReductions.R_itp_gaussian_interference_channel_R1_H2_R1_H1_R1
import Mathlib

/- Credit: Umberto Perna (@UPerna), with OpenAI Codex.
   Reduce the weak-link converse by eliminating four one-phase signaling
   choices and two-phase orthogonal signaling under the average budgets.
   The two outstanding hypotheses concern operational codes. -/
namespace OMA.R_itp_gaussian_interference_channel_R1_H2_R1_H1_R1_H3_R1

open OMA.S_itp_gaussian_interference_channel
open scoped BigOperators


variable {a b X Y r s : ℝ}

theorem private_common (hx : 0 ≤ X) (hy : 0 ≤ Y) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (u : r ≤ ((1 / 2 : ℝ) * log2 (1 + X))) (v : s ≤ ((1 / 2 : ℝ) * log2 (1 + (Y / (1 + b^2 * X)))))
    (w : r + s ≤ ((1 / 2 : ℝ) * log2 (1 + (X + a^2 * Y)))) :
    InGaussianHKRegion a b X Y r s := by
  refine ⟨hr, hs, 1, fun _ => 1, fun _ => 0, fun _ => X, fun _ => Y,
    fun _ => 0, by simp, by simp, by simp [hx,hy], by simp, by simp, ?_⟩
  try dsimp only
  simp [log2] at u v w ⊢
  exact ⟨u,v,w,by linarith,w,by linarith,by linarith⟩

theorem common_private (hx : 0 ≤ X) (hy : 0 ≤ Y) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (u : r ≤ ((1 / 2 : ℝ) * log2 (1 + (X / (1 + a^2 * Y))))) (v : s ≤ ((1 / 2 : ℝ) * log2 (1 + Y)))
    (w : r + s ≤ ((1 / 2 : ℝ) * log2 (1 + (Y + b^2 * X)))) :
    InGaussianHKRegion a b X Y r s := by
  refine ⟨hr, hs, 1, fun _ => 1, fun _ => X, fun _ => 0, fun _ => 0,
    fun _ => Y, by simp, by simp, by simp [hx,hy], by simp, by simp, ?_⟩
  try dsimp only
  simp [log2] at u v w ⊢
  repeat' first | constructor | linarith

theorem private_private (hx : 0 ≤ X) (hy : 0 ≤ Y) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (u : r ≤ ((1 / 2 : ℝ) * log2 (1 + (X / (1 + a^2 * Y))))) (v : s ≤ ((1 / 2 : ℝ) * log2 (1 + (Y / (1 + b^2 * X))))) :
    InGaussianHKRegion a b X Y r s := by
  refine ⟨hr, hs, 1, fun _ => 1, fun _ => 0, fun _ => X, fun _ => 0,
    fun _ => Y, by simp, by simp, by simp [hx,hy], by simp, by simp, ?_⟩
  try dsimp only
  simp [log2] at u v ⊢
  repeat' first | constructor | linarith

theorem power_mono {x y : ℝ} (h : InGaussianHKRegion a b x y r s)
    (hx : x ≤ X) (hy : y ≤ Y) : InGaussianHKRegion a b X Y r s := by
  obtain ⟨hr,hs,m,w,c,p,d,q,hw,hn,hp,hx',hy',rest⟩ := h
  exact ⟨hr,hs,m,w,c,p,d,q,hw,hn,hp,hx'.trans hx,hy'.trans hy,rest⟩

/-- Necessary tests for a counterexample. Quantification includes power backoff.
    Each disjunction identifies the constraint that the candidate must violate. -/
theorem exclusion_tests (hr : 0 ≤ r) (hs : 0 ≤ s)
    (outside : ¬ InGaussianHKRegion a b X Y r s) :
    ∀ x y : ℝ, 0 ≤ x → x ≤ X → 0 ≤ y → y ≤ Y →
    (((1 / 2 : ℝ) * log2 (1 + (x / (1 + a^2*y)))) < r ∨ ((1 / 2 : ℝ) * log2 (1 + (y / (1 + b^2*x)))) < s) ∧
    (((1 / 2 : ℝ) * log2 (1 + x)) < r ∨ ((1 / 2 : ℝ) * log2 (1 + (y / (1 + b^2*x)))) < s ∨ ((1 / 2 : ℝ) * log2 (1 + (x + a^2*y))) < r+s) ∧
    (((1 / 2 : ℝ) * log2 (1 + (x / (1 + a^2*y)))) < r ∨ ((1 / 2 : ℝ) * log2 (1 + y)) < s ∨ ((1 / 2 : ℝ) * log2 (1 + (y + b^2*x))) < r+s) := by
  intro x y hx hX hy hY
  refine ⟨?_,?_,?_⟩
  · by_contra! h
    exact outside (power_mono (private_private hx hy hr hs h.1 h.2) hX hY)
  · by_contra! h
    exact outside (power_mono (private_common hx hy hr hs h.1 h.2.1 h.2.2) hX hY)
  · by_contra! h
    exact outside (power_mono (common_private hx hy hr hs h.1 h.2.1 h.2.2) hX hY)

/-- With both receiver sum bounds and individual caps available, any
    counterexample has to beat treating interference as noise for BOTH users. -/
theorem both_strict (hx : 0 ≤ X) (hy : 0 ≤ Y) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (u : r ≤ ((1 / 2 : ℝ) * log2 (1 + X))) (v : s ≤ ((1 / 2 : ℝ) * log2 (1 + Y)))
    (wa : r+s ≤ ((1 / 2 : ℝ) * log2 (1 + (X + a^2*Y)))) (wb : r+s ≤ ((1 / 2 : ℝ) * log2 (1 + (Y + b^2*X))))
    (outside : ¬ InGaussianHKRegion a b X Y r s) :
    ((1 / 2 : ℝ) * log2 (1 + (X / (1 + a^2*Y)))) < r ∧ ((1 / 2 : ℝ) * log2 (1 + (Y / (1 + b^2*X)))) < s := by
  constructor
  · exact lt_of_not_ge fun h => outside (common_private hx hy hr hs h v wb)
  · exact lt_of_not_ge fun h => outside (private_common hx hy hr hs u h wa)


theorem common_common (hx : 0 ≤ X) (hy : 0 ≤ Y) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (u : r ≤ ((1 / 2 : ℝ) * log2 (1 + X))) (v : s ≤ ((1 / 2 : ℝ) * log2 (1 + Y))) (u' : r ≤ ((1 / 2 : ℝ) * log2 (1 + (b^2*X)))) (v' : s ≤ ((1 / 2 : ℝ) * log2 (1 + (a^2*Y))))
    (wa : r+s ≤ ((1 / 2 : ℝ) * log2 (1 + (X + a^2*Y)))) (wb : r+s ≤ ((1 / 2 : ℝ) * log2 (1 + (Y + b^2*X)))) :
    InGaussianHKRegion a b X Y r s := by
  refine ⟨hr, hs, 1, fun _ => 1, fun _ => X, fun _ => 0, fun _ => Y,
    fun _ => 0, by simp, by simp, by simp [hx,hy], by simp, by simp, ?_⟩
  try dsimp only
  simp [log2] at u v u' v' wa wb ⊢
  repeat' first | constructor | linarith

lemma chain (hx : 0 ≤ X) (hy : 0 ≤ Y) :
    ((1 / 2 : ℝ) * log2 (1 + (X + Y))) = ((1 / 2 : ℝ) * log2 (1 + (X / (1 + Y)))) + ((1 / 2 : ℝ) * log2 (1 + Y)) := by
  have hp : 0 < 1 + Y := by linarith
  have hq : 0 < 1 + X / (1 + Y) := by linarith [div_nonneg hx hp.le]
  have e : 1 + (X + Y) = (1 + X / (1 + Y)) * (1 + Y) := by
    rw [add_mul, div_mul_cancel₀ _ hp.ne']; ring
  unfold log2
  rw [e, Real.log_mul hq.ne' hp.ne', add_div, mul_add]

/-- At any gains, the two receiver sum constraints together with the
    individual single-user constraints suffice for Gaussian HK membership. -/
theorem sum_screen (hx : 0 ≤ X) (hy : 0 ≤ Y) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (u : r ≤ ((1 / 2 : ℝ) * log2 (1 + X))) (v : s ≤ ((1 / 2 : ℝ) * log2 (1 + Y)))
    (wa : r+s ≤ ((1 / 2 : ℝ) * log2 (1 + (X + a^2*Y)))) (wb : r+s ≤ ((1 / 2 : ℝ) * log2 (1 + (Y + b^2*X)))) :
    InGaussianHKRegion a b X Y r s := by
  by_contra outside
  obtain ⟨h₁,h₂⟩ := both_strict hx hy hr hs u v wa wb outside
  apply outside
  apply common_common hx hy hr hs u v _ _ wa wb
  · rw [chain hy (mul_nonneg (sq_nonneg b) hx)] at wb
    linarith
  · rw [chain hx (mul_nonneg (sq_nonneg a) hy)] at wa
    linarith


/-- Any counterexample satisfying the standard single-user and strong-link
    converses must violate both tests at the SAME weak receiver. -/
theorem weak_receiver (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : 0 ≤ X) (hy : 0 ≤ Y) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (u : r ≤ ((1 / 2 : ℝ) * log2 (1 + X))) (v : s ≤ ((1 / 2 : ℝ) * log2 (1 + Y)))
    (sa : 1 ≤ a → r+s ≤ ((1 / 2 : ℝ) * log2 (1 + (X + a^2*Y))))
    (sb : 1 ≤ b → r+s ≤ ((1 / 2 : ℝ) * log2 (1 + (Y + b^2*X))))
    (outside : ¬ InGaussianHKRegion a b X Y r s) :
    (0 < a ∧ a < 1 ∧ ((1 / 2 : ℝ) * log2 (1 + (X + a^2*Y))) < r+s ∧ ((1 / 2 : ℝ) * log2 (1 + (X / (1 + a^2*Y)))) < r) ∨
    (0 < b ∧ b < 1 ∧ ((1 / 2 : ℝ) * log2 (1 + (Y + b^2*X))) < r+s ∧ ((1 / 2 : ℝ) * log2 (1 + (Y / (1 + b^2*X)))) < s) := by
  have left (h : ((1 / 2 : ℝ) * log2 (1 + (X + a^2*Y))) < r+s) (t : ((1 / 2 : ℝ) * log2 (1 + (X / (1 + a^2*Y)))) < r) :
      0 < a ∧ a < 1 := by
    refine ⟨lt_of_le_of_ne ha ?_, lt_of_not_ge fun h' => h.not_ge (sa h')⟩
    intro e
    subst a
    simp at t u
    exact t.not_ge u
  have right (h : ((1 / 2 : ℝ) * log2 (1 + (Y + b^2*X))) < r+s) (t : ((1 / 2 : ℝ) * log2 (1 + (Y / (1 + b^2*X)))) < s) :
      0 < b ∧ b < 1 := by
    refine ⟨lt_of_le_of_ne hb ?_, lt_of_not_ge fun h' => h.not_ge (sb h')⟩
    intro e
    subst b
    simp at t v
    exact t.not_ge v
  by_cases wa : r+s ≤ ((1 / 2 : ℝ) * log2 (1 + (X + a^2*Y)))
  · have h := lt_of_not_ge fun wb => outside (sum_screen hx hy hr hs u v wa wb)
    have t := lt_of_not_ge fun k => outside (private_common hx hy hr hs u k wa)
    exact Or.inr ⟨(right h t).1,(right h t).2,h,t⟩
  have h := lt_of_not_ge wa
  by_cases t : ((1 / 2 : ℝ) * log2 (1 + (X / (1 + a^2*Y)))) < r
  · exact Or.inl ⟨(left h t).1,(left h t).2,h,t⟩
  have k := le_of_not_gt t
  have j := lt_of_not_ge fun wb => outside (common_private hx hy hr hs k v wb)
  have l := lt_of_not_ge fun z => outside (private_private hx hy hr hs k z)
  exact Or.inr ⟨(right j l).1,(right j l).2,j,l⟩


theorem orthogonal {t x y : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (px : t*x ≤ X) (py : (1-t)*y ≤ Y)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (u : r ≤ t*((1 / 2 : ℝ) * log2 (1 + x))) (v : s ≤ (1-t)*((1 / 2 : ℝ) * log2 (1 + y))) :
    InGaussianHKRegion a b X Y r s := by
  refine ⟨hr,hs,2, ![t,1-t], ![0,0], ![x,0], ![0,0], ![0,y],
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> simp [ht,ht']
  · simp [Fin.sum_univ_two]
  · intro i
    fin_cases i <;> simp [hx,hy]
  · simpa [Fin.sum_univ_two] using px
  · simpa [Fin.sum_univ_two] using py
  · try dsimp only
    simp [log2,Fin.sum_univ_two] at u v ⊢
    repeat' first | constructor | linarith

open Real MeasureTheory
open scoped Classical

lemma count_lb (n : ℕ) (R : ℝ) : 1 ≤ ((Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R)))) : ℝ) := by
  exact_mod_cast (le_max_left 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R))))

lemma rate_floor (n : ℕ) (R : ℝ) :
    n * R * log 2 - log 2 ≤ log ((Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R))))) := by
  have h : (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R)) : ℝ) ≤ (Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R)))) := by
    exact_mod_cast (le_max_right 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R))))
  have h' : (2 : ℝ) ^ ((n : ℝ) * R) ≤ 2 * (Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R)))) := by
    linarith [count_lb n R, Nat.lt_floor_add_one ((2 : ℝ) ^ ((n : ℝ) * R))]
  have pos : 0 < ((Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R)))) : ℝ) := by linarith [count_lb n R]
  have k := log_le_log (by positivity) h'
  rw [log_rpow (by norm_num), log_mul (by norm_num) pos.ne'] at k
  linarith

theorem asymptotic (R C L : ℝ) (hr : 0 ≤ R)
    (bound : ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (1-ε) * ((n:ℝ)*R*log 2-L) ≤ n*C+1) :
    R ≤ C / log 2 := by
  have l : 0 < log 2 := log_pos (by norm_num)
  rw [le_div_iff₀ l]
  by_contra! h
  let d := R * log 2 - C
  have hd : 0 < d := sub_pos.mpr h
  let A := R * log 2
  have ha : 0 ≤ A := mul_nonneg hr l.le
  let ε := min (1/2 : ℝ) (d / (2*(A+1)))
  have he : 0 < ε := by unfold ε; positivity
  have he' : ε < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have heA : ε * (2*(A+1)) ≤ d := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have gap : 0 < (1-ε)*A-C := by unfold d at *; unfold A at *; linarith
  obtain ⟨N,hN⟩ := bound ε he he'
  obtain ⟨m,hm⟩ := exists_nat_gt ((1+(1-ε)*L)/((1-ε)*A-C))
  have big := (div_lt_iff₀ gap).mp (hm.trans_le (Nat.cast_le.mpr (le_max_right N m)))
  have small := hN (max N m) (le_max_left _ _)
  unfold A at big
  linarith

theorem pair_rate (r s P : ℝ) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (bound : ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (1-ε) * log (((Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * r)))) : ℝ) * (Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * s))))) ≤ (n:ℝ)*(log (1+P)/2)+1) :
    r+s ≤ (1/2:ℝ) * (log (1+P) / log 2) := by
  rw [show (1/2:ℝ) * (log (1+P) / log 2) = (log (1+P)/2)/log 2 by ring]
  apply asymptotic _ _ (2*log 2) (add_nonneg hr hs)
  intro ε he he'
  obtain ⟨N,h⟩ := bound ε he he'
  refine ⟨N, fun n hn => le_trans ?_ (h n hn)⟩
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr he'.le)
  rw [log_mul (by linarith [count_lb n r]) (by linarith [count_lb n s])]
  linarith [rate_floor n r, rate_floor n s]



theorem single_rate (r P : ℝ) (hr : 0 ≤ r)
    (bound : ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (1-ε) * log ((Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * r))))) ≤ (n:ℝ)*(log (1+P)/2)+1) :
    r ≤ (1/2:ℝ) * (log (1+P) / log 2) := by
  rw [show (1/2:ℝ) * (log (1+P) / log 2) = (log (1+P)/2)/log 2 by ring]
  apply asymptotic _ _ (log 2) hr
  intro ε he he'
  obtain ⟨N,h⟩ := bound ε he he'
  exact ⟨N, fun n hn => (mul_le_mul_of_nonneg_left (rate_floor n r)
    (sub_nonneg.mpr he'.le)).trans (h n hn)⟩


/-- A one-block converse, with no asymptotic quantifiers. The joint decoder
    on a strong link is allowed twice the original average error. -/
def H1 : Prop :=
  ∀ (a b P₁ P₂ : ℝ), 0 ≤ a → 0 ≤ b → 0 < P₁ → 0 < P₂ →
    ¬ ((a = 0 ∨ 1 ≤ a) ∧ (b = 0 ∨ 1 ≤ b)) →
    ∀ (ε : ℝ), 0 < ε → ε < 1 → ∀ (n M₁ M₂ : ℕ), 0 < n → 0 < M₁ → 0 < M₂ →
    (∃ (enc₁ : Fin M₁ → Fin n → ℝ) (enc₂ : Fin M₂ → Fin n → ℝ)
      (dec₁ : (Fin n → ℝ) → Fin M₁) (dec₂ : (Fin n → ℝ) → Fin M₂),
      Measurable dec₁ ∧ Measurable dec₂ ∧
      (∀ m₁, (∑ i : Fin n, (enc₁ m₁ i) ^ 2) ≤ (n : ℝ) * P₁) ∧
      (∀ m₂, (∑ i : Fin n, (enc₂ m₂ i) ^ 2) ≤ (n : ℝ) * P₂) ∧
      let errProb (m₁ : Fin M₁) (m₂ : Fin M₂) : ℝ :=
        (∫⁻ z₁ : Fin n → ℝ, ∫⁻ z₂ : Fin n → ℝ,
          let g₁ := ∏ i : Fin n, gaussianPdf1D 1 (z₁ i)
          let g₂ := ∏ i : Fin n, gaussianPdf1D 1 (z₂ i)
          let y₁ := fun i => enc₁ m₁ i + a * enc₂ m₂ i + z₁ i
          let y₂ := fun i => b * enc₁ m₁ i + enc₂ m₂ i + z₂ i
          if dec₁ y₁ ≠ m₁ ∨ dec₂ y₂ ≠ m₂ then ENNReal.ofReal (g₁ * g₂) else 0).toReal
      ((1 : ℝ) / ((M₁ * M₂ : ℕ) : ℝ)) * ∑ m₁ : Fin M₁, ∑ m₂ : Fin M₂, errProb m₁ m₂ ≤ ε / 2) →
    (1-ε) * log M₁ ≤ (n:ℝ)*(log (1+P₁)/2)+1 ∧
    (1-ε) * log M₂ ≤ (n:ℝ)*(log (1+P₂)/2)+1 ∧
    (1 ≤ a → (1-ε) * log ((M₁:ℝ)*M₂) ≤ (n:ℝ)*(log (1+(P₁+a^2*P₂))/2)+1) ∧
    (1 ≤ b → (1-ε) * log ((M₁:ℝ)*M₂) ≤ (n:ℝ)*(log (1+(P₂+b^2*P₁))/2)+1)

theorem operational (bounds : H1) :
  ∀ (a b X Y r s : ℝ), 0 ≤ a → 0 ≤ b → 0 < X → 0 < Y →
    ¬ ((a = 0 ∨ 1 ≤ a) ∧ (b = 0 ∨ 1 ≤ b)) →
    InGaussianICAchievable a b X Y r s →
    r ≤ ((1 / 2 : ℝ) * log2 (1 + X)) ∧ s ≤ ((1 / 2 : ℝ) * log2 (1 + Y)) ∧ (1 ≤ a → r+s ≤ ((1 / 2 : ℝ) * log2 (1 + (X + a^2*Y)))) ∧
      (1 ≤ b → r+s ≤ ((1 / 2 : ℝ) * log2 (1 + (Y + b^2*X)))) := by
  intro a b X Y r s ha hb hx hy sector hz
  have blocks (ε : ℝ) (he : 0 < ε) (he' : ε < 1) :
      ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    (1-ε) * log (Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * r)))) ≤ (n:ℝ)*(log (1+X)/2)+1 ∧
    (1-ε) * log (Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * s)))) ≤ (n:ℝ)*(log (1+Y)/2)+1 ∧
    (1 ≤ a → (1-ε) * log (((Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * r)))):ℝ)*(Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * s))))) ≤ (n:ℝ)*(log (1+(X+a^2*Y))/2)+1) ∧
    (1 ≤ b → (1-ε) * log (((Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * r)))):ℝ)*(Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * s))))) ≤ (n:ℝ)*(log (1+(Y+b^2*X))/2)+1) := by
    obtain ⟨N,hN⟩ := hz.2.2 (ε/2) (by positivity)
    exact ⟨max N 1, fun (n : ℕ) (hn : max N 1 ≤ n) =>
      bounds a b X Y ha hb hx hy sector ε he he' n (Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * r)))) (Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * s))))
        (lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_right _ _) hn))
        (lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _))
        (lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _))
        (hN n (le_trans (le_max_left _ _) hn))⟩
  refine ⟨single_rate r X hz.1 ?_, single_rate s Y hz.2.1 ?_, ?_, ?_⟩
  · intro ε he he'
    obtain ⟨N,hN⟩ := blocks ε he he'
    exact ⟨N, fun n hn => (hN n hn).1⟩
  · intro ε he he'
    obtain ⟨N,hN⟩ := blocks ε he he'
    exact ⟨N, fun n hn => (hN n hn).2.1⟩
  · intro h
    apply pair_rate r s (X+a^2*Y) hz.1 hz.2.1
    intro ε he he'
    obtain ⟨N,hN⟩ := blocks ε he he'
    exact ⟨N, fun n hn => (hN n hn).2.2.1 h⟩
  · intro h
    apply pair_rate r s (Y+b^2*X) hz.1 hz.2.1
    intro ε he he'
    obtain ⟨N,hN⟩ := blocks ε he he'
    exact ⟨N, fun n hn => (hN n hn).2.2.2 h⟩

/-- The remaining region requires a double violation at one weak receiver,
    even after excluding all orthogonal allocations and power backoffs. -/
def H2 : Prop :=
  ∀ (a b X Y r s : ℝ), 0 ≤ a → 0 ≤ b → 0 < X → 0 < Y →
    InGaussianICAchievable a b X Y r s →
    r ≤ ((1 / 2 : ℝ) * log2 (1 + X)) → s ≤ ((1 / 2 : ℝ) * log2 (1 + Y)) →
    ((0 < a ∧ a < 1 ∧ ((1 / 2 : ℝ) * log2 (1 + (X + a^2*Y))) < r+s ∧ ((1 / 2 : ℝ) * log2 (1 + (X / (1 + a^2*Y)))) < r) ∨
     (0 < b ∧ b < 1 ∧ ((1 / 2 : ℝ) * log2 (1 + (Y + b^2*X))) < r+s ∧ ((1 / 2 : ℝ) * log2 (1 + (Y / (1 + b^2*X)))) < s)) →
    (∀ x y : ℝ, 0 ≤ x → x ≤ X → 0 ≤ y → y ≤ Y →
      (((1 / 2 : ℝ) * log2 (1 + (x / (1 + a^2*y)))) < r ∨ ((1 / 2 : ℝ) * log2 (1 + (y / (1 + b^2*x)))) < s) ∧
      (((1 / 2 : ℝ) * log2 (1 + x)) < r ∨ ((1 / 2 : ℝ) * log2 (1 + (y / (1 + b^2*x)))) < s ∨ ((1 / 2 : ℝ) * log2 (1 + (x + a^2*y))) < r+s) ∧
      (((1 / 2 : ℝ) * log2 (1 + (x / (1 + a^2*y)))) < r ∨ ((1 / 2 : ℝ) * log2 (1 + y)) < s ∨ ((1 / 2 : ℝ) * log2 (1 + (y + b^2*x))) < r+s)) →
    (∀ t x y : ℝ, 0 ≤ t → t ≤ 1 → 0 ≤ x → 0 ≤ y → t*x ≤ X → (1-t)*y ≤ Y →
      t*((1 / 2 : ℝ) * log2 (1 + x)) < r ∨ (1-t)*((1 / 2 : ℝ) * log2 (1 + y)) < s) →
    (r,s) ∈ closure { z : ℝ × ℝ | InGaussianHKRegion a b X Y z.1 z.2 }

theorem main : H1 → H2 → OMA.R_itp_gaussian_interference_channel_R1_H2_R1_H1_R1.H3 := by
  intro bounds residual a b X Y ha hb hx hy sector z hz
  rcases z with ⟨r,s⟩
  change InGaussianICAchievable a b X Y r s at hz
  obtain ⟨u,v,sa,sb⟩ := operational bounds a b X Y r s ha hb hx hy sector hz
  by_cases inside : InGaussianHKRegion a b X Y r s
  · exact subset_closure inside
  refine residual a b X Y r s ha hb hx hy hz u v
    (weak_receiver ha hb hx.le hy.le hz.1 hz.2.1 u v sa sb inside)
    (exclusion_tests hz.1 hz.2.1 inside) ?_
  intro t x y ht ht' h₁ h₂ px py
  by_contra! h
  exact inside (orthogonal ht ht' h₁ h₂ px py hz.1 hz.2.1 h.1 h.2)

end OMA.R_itp_gaussian_interference_channel_R1_H2_R1_H1_R1_H3_R1
