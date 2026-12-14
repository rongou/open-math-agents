import OMAStatements.S_mo_472790

namespace OMA.S_mo_472790

/-! ### Part 1 helpers: Word metric and Cayley Laplacian -/

private lemma wordDist_one {G : Type*} [Group G] (S : Finset G) :
    wordDist S 1 = 0 := by
  unfold wordDist
  exact Nat.le_zero.mp (Nat.sInf_le ⟨[], rfl, by simp, rfl⟩)

private lemma wordDist_exists {G : Type*} [Group G] {S : Finset G} (hS : IsSymmGen S) (g : G) :
    ∃ w : List G, w.length = wordDist S g ∧ (∀ s ∈ w, s ∈ S) ∧ w.prod = g := by
  rcases hS.2 g with ⟨w, hwS, hwp⟩
  have hne : {k : ℕ | ∃ w : List G, w.length = k ∧ (∀ s ∈ w, s ∈ S) ∧ w.prod = g}.Nonempty :=
    ⟨w.length, w, rfl, hwS, hwp⟩
  exact Nat.sInf_mem hne

private lemma wordDist_le_of_word {G : Type*} [Group G] {S : Finset G}
    {w : List G} (hwS : ∀ s ∈ w, s ∈ S) :
    wordDist S w.prod ≤ w.length :=
  Nat.sInf_le ⟨w, rfl, hwS, rfl⟩

private lemma list_prod_reverse_map_inv {G : Type*} [Group G] (w : List G) :
    (w.reverse.map (·⁻¹)).prod = w.prod⁻¹ := by
  induction w with
  | nil => simp
  | cons a tl ih =>
    rw [List.reverse_cons, List.map_append, List.prod_append, List.map_singleton, List.prod_singleton, ih, List.prod_cons, mul_inv_rev]

private lemma wordDist_inv_le {G : Type*} [Group G] {S : Finset G} (hS : IsSymmGen S) (g : G) :
    wordDist S g⁻¹ ≤ wordDist S g := by
  rcases wordDist_exists hS g with ⟨w, hlen, hwS, hwp⟩
  have hmem : ∀ s ∈ w.reverse.map (·⁻¹), s ∈ S := by
    intro s hs
    rcases List.mem_map.mp hs with ⟨t, ht, rfl⟩
    exact hS.1 t (hwS t (List.mem_reverse.mp ht))
  have hle := wordDist_le_of_word hmem
  rw [list_prod_reverse_map_inv, hwp, List.length_map, List.length_reverse, hlen] at hle
  exact hle

private lemma wordDist_inv {G : Type*} [Group G] {S : Finset G} (hS : IsSymmGen S) (g : G) :
    wordDist S g⁻¹ = wordDist S g := by
  apply le_antisymm (wordDist_inv_le hS g)
  have h := wordDist_inv_le hS g⁻¹
  rwa [inv_inv] at h

private lemma wordDist_mul_le {G : Type*} [Group G] {S : Finset G} (hS : IsSymmGen S) (g h : G) :
    wordDist S (g * h) ≤ wordDist S g + wordDist S h := by
  rcases wordDist_exists hS g with ⟨w₁, hl₁, hS₁, hp₁⟩
  rcases wordDist_exists hS h with ⟨w₂, hl₂, hS₂, hp₂⟩
  have hmem : ∀ s ∈ w₁ ++ w₂, s ∈ S := by
    intro s hs
    rcases List.mem_append.mp hs with h1 | h2
    · exact hS₁ s h1
    · exact hS₂ s h2
  have hle := wordDist_le_of_word hmem
  rw [List.prod_append, hp₁, hp₂, List.length_append, hl₁, hl₂] at hle
  exact hle

private lemma wordDist_mem_le_one {G : Type*} [Group G] {S : Finset G} {s : G} (hs : s ∈ S) :
    wordDist S s ≤ 1 := by
  have hle := wordDist_le_of_word (S := S) (w := [s]) (by simp [hs])
  simpa using hle

private lemma wordDist_lipschitz {G : Type*} [Group G] {S : Finset G} (hS : IsSymmGen S)
    (g : G) {s : G} (hs : s ∈ S) :
    |(wordDist S (g * s) : ℝ) - (wordDist S g : ℝ)| ≤ 1 := by
  have h1 : wordDist S (g * s) ≤ wordDist S g + 1 :=
    le_trans (wordDist_mul_le hS g s) (Nat.add_le_add_left (wordDist_mem_le_one hs) _)
  have h2 : wordDist S g ≤ wordDist S (g * s) + 1 := by
    have hinv : s⁻¹ ∈ S := hS.1 s hs
    have hmul := wordDist_mul_le hS (g * s) s⁻¹
    rw [mul_inv_cancel_right] at hmul
    exact le_trans hmul (Nat.add_le_add_left (wordDist_mem_le_one hinv) _)
  have h1' : (wordDist S (g * s) : ℝ) ≤ (wordDist S g : ℝ) + 1 := by exact_mod_cast h1
  have h2' : (wordDist S g : ℝ) ≤ (wordDist S (g * s) : ℝ) + 1 := by exact_mod_cast h2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma sum_inv_symm {G α : Type*} [Group G] [AddCommMonoid α]
    {S : Finset G} (hS : ∀ s ∈ S, s⁻¹ ∈ S) (F : G → α) :
    ∑ s ∈ S, F s⁻¹ = ∑ s ∈ S, F s := by
  refine Finset.sum_bij (fun s _ => s⁻¹) ?_ ?_ ?_ ?_
  · intro s hs; exact hS s hs
  · intro s₁ _ s₂ _ h; exact inv_injective h
  · intro s hs; exact ⟨s⁻¹, hS s hs, inv_inv s⟩
  · intro s _; rfl

private lemma green_bilinear {G : Type*} [Group G] [Fintype G]
    {S : Finset G} (hS : ∀ s ∈ S, s⁻¹ ∈ S) (f₁ f₂ : G → ℂ) :
    ∑ g : G, ∑ s ∈ S, star (f₁ (g * s) - f₁ g) * (f₂ (g * s) - f₂ g) =
      2 * ∑ g : G, star (f₁ g) * cayleyLaplacian S f₂ g := by
  have hexp : ∀ g : G, ∀ s : G,
      star (f₁ (g * s) - f₁ g) * (f₂ (g * s) - f₂ g) =
        (star (f₁ (g * s)) * f₂ (g * s) + star (f₁ g) * f₂ g) -
        (star (f₁ (g * s)) * f₂ g + star (f₁ g) * f₂ (g * s)) := by
    intro g s
    rw [star_sub]
    ring
  simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have h1 : ∑ g : G, ∑ s ∈ S, star (f₁ (g * s)) * f₂ (g * s) =
      ∑ g : G, ∑ _s ∈ S, star (f₁ g) * f₂ g := by
    rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ)]
    refine Finset.sum_congr rfl fun s _ => ?_
    exact Fintype.sum_equiv (Equiv.mulRight s) _ _ fun _ => rfl
  have h2 : ∑ g : G, ∑ s ∈ S, star (f₁ (g * s)) * f₂ g =
      ∑ g : G, ∑ s ∈ S, star (f₁ g) * f₂ (g * s) := by
    rw [Finset.sum_comm]
    have hstep : ∀ s : G, ∑ g : G, star (f₁ (g * s)) * f₂ g =
        ∑ g : G, star (f₁ g) * f₂ (g * s⁻¹) := by
      intro s
      exact Fintype.sum_equiv (Equiv.mulRight s) _ _ fun g => by simp
    simp_rw [hstep]
    rw [sum_inv_symm hS (fun s => ∑ g : G, star (f₁ g) * f₂ (g * s)), Finset.sum_comm]
  rw [h1, h2]
  have hlap : ∑ g : G, star (f₁ g) * cayleyLaplacian S f₂ g =
      (∑ g : G, ∑ _s ∈ S, star (f₁ g) * f₂ g) -
      (∑ g : G, ∑ s ∈ S, star (f₁ g) * f₂ (g * s)) := by
    unfold cayleyLaplacian
    simp_rw [Finset.mul_sum, mul_sub, Finset.sum_sub_distrib]
  rw [hlap]
  ring

private lemma green_identity {G : Type*} [Group G] [Fintype G]
    {S : Finset G} (hS : ∀ s ∈ S, s⁻¹ ∈ S) (f : G → ℂ) :
    dirichletEnergy S f =
      ((∑ g : G, star (f g) * cayleyLaplacian S f g) / (Fintype.card G : ℂ)).re := by
  have hgb := green_bilinear hS f f
  have hlhs : ∑ g : G, ∑ s ∈ S, star (f (g * s) - f g) * (f (g * s) - f g) =
      Complex.ofReal (∑ g : G, ∑ s ∈ S, ‖f (g * s) - f g‖ ^ 2) := by
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [hlhs] at hgb
  have hdiv : (∑ g : G, star (f g) * cayleyLaplacian S f g) / (Fintype.card G : ℂ) =
      Complex.ofReal (dirichletEnergy S f) := by
    unfold dirichletEnergy
    have h2 : ∑ g : G, star (f g) * cayleyLaplacian S f g =
        Complex.ofReal (∑ g : G, ∑ s ∈ S, ‖f (g * s) - f g‖ ^ 2) / 2 := by
      rw [hgb]; ring
    rw [h2, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_natCast]
    ring
  rw [hdiv, Complex.ofReal_re]

private lemma laplacian_hermitian {G : Type*} [Group G] [Fintype G]
    {S : Finset G} (hS : ∀ s ∈ S, s⁻¹ ∈ S) (f₁ f₂ : G → ℂ) :
    ∑ g : G, star (f₂ g) * cayleyLaplacian S f₁ g =
      star (∑ g : G, star (f₁ g) * cayleyLaplacian S f₂ g) := by
  have h1 := green_bilinear hS f₁ f₂
  have h2 := green_bilinear hS f₂ f₁
  have hstar : star (∑ g : G, ∑ s ∈ S, star (f₁ (g * s) - f₁ g) * (f₂ (g * s) - f₂ g)) =
      ∑ g : G, ∑ s ∈ S, star (f₂ (g * s) - f₂ g) * (f₁ (g * s) - f₁ g) := by
    rw [star_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [star_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [star_mul, star_star]
  rw [h1, star_mul, show star (2 : ℂ) = 2 by simp] at hstar
  rw [h2] at hstar
  have h2ne : (2 : ℂ) ≠ 0 := two_ne_zero
  rw [mul_comm _ (2 : ℂ)] at hstar
  exact mul_left_cancel₀ h2ne hstar.symm

private lemma dirichletEnergy_nonneg {G : Type*} [Group G] [Fintype G]
    (S : Finset G) (f : G → ℂ) : 0 ≤ dirichletEnergy S f := by
  unfold dirichletEnergy
  exact div_nonneg
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (by positivity)

private lemma dirichletEnergy_wordDist_le {G : Type*} [Group G] [Fintype G]
    {S : Finset G} (hS : IsSymmGen S) :
    dirichletEnergy S (fun g => (wordDist S g : ℂ)) ≤ (S.card : ℝ) / 2 := by
  unfold dirichletEnergy
  have hGpos : (0 : ℝ) < (Fintype.card G : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hsum : ∑ g : G, ∑ s ∈ S, ‖((wordDist S (g * s) : ℂ) - (wordDist S g : ℂ))‖ ^ 2 ≤
      (Fintype.card G : ℝ) * (S.card : ℝ) := by
    have hterm : ∀ g : G, ∀ s ∈ S,
        ‖((wordDist S (g * s) : ℂ) - (wordDist S g : ℂ))‖ ^ 2 ≤ 1 := by
      intro g s hs
      have hlip := wordDist_lipschitz hS g hs
      have hnorm : ‖((wordDist S (g * s) : ℂ) - (wordDist S g : ℂ))‖ =
          |(wordDist S (g * s) : ℝ) - (wordDist S g : ℝ)| := by
        rw [← Complex.ofReal_natCast, ← Complex.ofReal_natCast, ← Complex.ofReal_sub,
          Complex.norm_real, Real.norm_eq_abs]
      rw [hnorm]
      nlinarith [abs_nonneg ((wordDist S (g * s) : ℝ) - (wordDist S g : ℝ))]
    calc
      ∑ g : G, ∑ s ∈ S, ‖((wordDist S (g * s) : ℂ) - (wordDist S g : ℂ))‖ ^ 2
        ≤ ∑ _g : G, ∑ _s ∈ S, (1 : ℝ) :=
          Finset.sum_le_sum fun g _ => Finset.sum_le_sum fun s hs => hterm g s hs
      _ = (Fintype.card G : ℝ) * (S.card : ℝ) := by
          simp [Finset.sum_const, nsmul_eq_mul]
  calc
    (∑ g : G, ∑ s ∈ S, ‖((wordDist S (g * s) : ℂ) - (wordDist S g : ℂ))‖ ^ 2) /
        (2 * (Fintype.card G : ℝ))
      ≤ ((Fintype.card G : ℝ) * (S.card : ℝ)) / (2 * (Fintype.card G : ℝ)) :=
        div_le_div_of_nonneg_right hsum (by positivity)
    _ = (S.card : ℝ) / 2 := by field_simp [ne_of_gt hGpos]

private lemma mean_ge_half_dist {G : Type*} [Group G] [Fintype G]
    {S : Finset G} (hS : IsSymmGen S) (g₀ : G) :
    (wordDist S g₀ : ℝ) / 2 ≤
      (∑ g : G, (wordDist S g : ℝ)) / (Fintype.card G : ℝ) := by
  have hGpos : (0 : ℝ) < (Fintype.card G : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have htri : ∀ g : G, (wordDist S g₀ : ℝ) ≤
      (wordDist S g : ℝ) + (wordDist S (g⁻¹ * g₀) : ℝ) := by
    intro g
    have h := wordDist_mul_le hS g (g⁻¹ * g₀)
    rw [mul_inv_cancel_left] at h
    exact_mod_cast h
  have hsum : (Fintype.card G : ℝ) * (wordDist S g₀ : ℝ) ≤
      2 * ∑ g : G, (wordDist S g : ℝ) := by
    have hbij : ∑ g : G, (wordDist S (g⁻¹ * g₀) : ℝ) = ∑ g : G, (wordDist S g : ℝ) := by
      let e : G ≃ G := (Equiv.inv G).trans (Equiv.mulRight g₀)
      exact Fintype.sum_equiv e _ _ fun g => rfl
    calc
      (Fintype.card G : ℝ) * (wordDist S g₀ : ℝ)
        = ∑ _g : G, (wordDist S g₀ : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ g : G, ((wordDist S g : ℝ) + (wordDist S (g⁻¹ * g₀) : ℝ)) :=
          Finset.sum_le_sum fun g _ => htri g
      _ = (∑ g : G, (wordDist S g : ℝ)) + ∑ g : G, (wordDist S (g⁻¹ * g₀) : ℝ) :=
          Finset.sum_add_distrib
      _ = 2 * ∑ g : G, (wordDist S g : ℝ) := by rw [hbij]; ring
  rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) hGpos]
  linarith

/-! ### Part 2 helpers: Spectral residual & variance bounds -/

private lemma cayleyLaplacian_add {G : Type*} [Group G] (S : Finset G) (f₁ f₂ : G → ℂ) (g : G) :
    cayleyLaplacian S (fun x => f₁ x + f₂ x) g =
      cayleyLaplacian S f₁ g + cayleyLaplacian S f₂ g := by
  unfold cayleyLaplacian
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  ring

private lemma dirichletEnergy_add_of_orth {G : Type*} [Group G] [Fintype G]
    {S : Finset G} (hS : ∀ s ∈ S, s⁻¹ ∈ S) (f₁ f₂ : G → ℂ)
    (horth : ∑ g : G, star (f₁ g) * cayleyLaplacian S f₂ g = 0) :
    dirichletEnergy S (fun g => f₁ g + f₂ g) =
      dirichletEnergy S f₁ + dirichletEnergy S f₂ := by
  rw [green_identity hS, green_identity hS, green_identity hS]
  have horth2 : ∑ g : G, star (f₂ g) * cayleyLaplacian S f₁ g = 0 := by
    rw [laplacian_hermitian hS f₁ f₂, horth, star_zero]
  have hsum : ∑ g : G, star (f₁ g + f₂ g) * cayleyLaplacian S (fun x => f₁ x + f₂ x) g =
      (∑ g : G, star (f₁ g) * cayleyLaplacian S f₁ g) +
      (∑ g : G, star (f₂ g) * cayleyLaplacian S f₂ g) := by
    have hterm : ∀ g : G, star (f₁ g + f₂ g) * cayleyLaplacian S (fun x => f₁ x + f₂ x) g =
        star (f₁ g) * cayleyLaplacian S f₁ g +
        star (f₁ g) * cayleyLaplacian S f₂ g +
        star (f₂ g) * cayleyLaplacian S f₁ g +
        star (f₂ g) * cayleyLaplacian S f₂ g := by
      intro g
      rw [star_add, cayleyLaplacian_add]
      ring
    simp_rw [hterm, Finset.sum_add_distrib]
    rw [horth, horth2]
    ring
  rw [hsum, add_div, Complex.add_re]

private lemma sum_cayleyLaplacian {G : Type*} [Group G] [Fintype G]
    (S : Finset G) (h : G → ℂ) :
    ∑ g : G, cayleyLaplacian S h g = 0 := by
  unfold cayleyLaplacian
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun s _ => ?_
  rw [Finset.sum_sub_distrib]
  have hshift : ∑ g : G, h (g * s) = ∑ g : G, h g :=
    Fintype.sum_equiv (Equiv.mulRight s) _ _ fun _ => rfl
  rw [hshift, sub_self]

private lemma part2 {G : Type} [Group G] [Fintype G] [DecidableEq G]
    (S : Finset G) (hS : IsSymmGen S) :
    (∀ (f_low f_high : G → ℂ) (Λ : ℝ),
      0 < Λ →
      (∀ g : G, f_low g + f_high g = (wordDist S g : ℂ)) →
      ∑ g : G, star (f_low g) * cayleyLaplacian S f_high g = 0 →
      Λ * l2NormSq f_high ≤ dirichletEnergy S f_high →
      l2NormSq (fun g => (wordDist S g : ℂ) - f_low g) ≤ (S.card : ℝ) / (2 * Λ)) ∧
    (∀ (lam₁ : ℝ), 0 < lam₁ →
      (∀ h : G → ℂ, ∑ g : G, h g = 0 → lam₁ * l2NormSq h ≤ dirichletEnergy S h) →
      l2NormSq (fun g => (wordDist S g : ℂ) -
        Complex.ofReal ((∑ x : G, (wordDist S x : ℝ)) / (Fintype.card G : ℝ))) ≤
        (S.card : ℝ) / (2 * lam₁)) := by
  have hspec : ∀ (f_low f_high : G → ℂ) (Λ : ℝ),
      0 < Λ →
      (∀ g : G, f_low g + f_high g = (wordDist S g : ℂ)) →
      ∑ g : G, star (f_low g) * cayleyLaplacian S f_high g = 0 →
      Λ * l2NormSq f_high ≤ dirichletEnergy S f_high →
      l2NormSq (fun g => (wordDist S g : ℂ) - f_low g) ≤ (S.card : ℝ) / (2 * Λ) := by
    intro f_low f_high Λ hΛ hdecomp horth hlb
    have hdiff : (fun g => (wordDist S g : ℂ) - f_low g) = f_high := by
      ext g; rw [← hdecomp g]; ring
    rw [hdiff]
    have hfun : (fun g => f_low g + f_high g) = (fun g => (wordDist S g : ℂ)) := funext hdecomp
    have hadd := dirichletEnergy_add_of_orth hS.1 f_low f_high horth
    rw [hfun] at hadd
    have hle : Λ * l2NormSq f_high ≤ (S.card : ℝ) / 2 := by
      have h1 : dirichletEnergy S f_high ≤ dirichletEnergy S (fun g => (wordDist S g : ℂ)) := by
        linarith [dirichletEnergy_nonneg S f_low]
      exact le_trans hlb (le_trans h1 (dirichletEnergy_wordDist_le hS))
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * Λ)]
    linarith
  refine ⟨hspec, ?_⟩
  intro lam₁ hlam₁ hgap
  let μ : ℝ := (∑ x : G, (wordDist S x : ℝ)) / (Fintype.card G : ℝ)
  let f_low : G → ℂ := fun _ => Complex.ofReal μ
  let f_high : G → ℂ := fun g => (wordDist S g : ℂ) - Complex.ofReal μ
  have hdecomp : ∀ g : G, f_low g + f_high g = (wordDist S g : ℂ) := by
    intro g; dsimp only [f_low, f_high]; ring
  have horth : ∑ g : G, star (f_low g) * cayleyLaplacian S f_high g = 0 := by
    dsimp only [f_low]
    rw [← Finset.mul_sum, sum_cayleyLaplacian, mul_zero]
  have hsum0 : ∑ g : G, f_high g = 0 := by
    dsimp only [f_high]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hGpos : (0 : ℝ) < (Fintype.card G : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hreal : (Fintype.card G : ℝ) * μ = ∑ x : G, (wordDist S x : ℝ) := by
      dsimp only [μ]; field_simp [ne_of_gt hGpos]
    have hL : ∑ g : G, (wordDist S g : ℂ) = Complex.ofReal (∑ x : G, (wordDist S x : ℝ)) := by
      rw [Complex.ofReal_sum]; simp
    rw [hL, ← Complex.ofReal_natCast, ← Complex.ofReal_mul, hreal, sub_self]
  exact hspec f_low f_high lam₁ hlam₁ hdecomp horth (hgap f_high hsum0)

/-! ### Part 3 helpers: Exact Fourier analysis on `Multiplicative (ZMod n)` -/

private lemma zmodChar_norm (n : ℕ) [NeZero n] (k : ZMod n) (g : Multiplicative (ZMod n)) :
    ‖zmodChar n k g‖ = 1 := by
  unfold zmodChar
  have harg : 2 * ↑Real.pi * Complex.I *
      ↑(k.val * (Multiplicative.toAdd g).val) / ↑n =
      (((2 * Real.pi * ((k.val * (Multiplicative.toAdd g).val : ℕ) : ℝ) / (n : ℝ)) : ℝ) : ℂ) *
        Complex.I := by
    push_cast; ring
  rw [harg, Complex.norm_exp_ofReal_mul_I]

private lemma zmodChar_one (n : ℕ) [NeZero n] (k : ZMod n) :
    zmodChar n k 1 = 1 := by
  unfold zmodChar
  simp

private lemma zmodChar_zero (n : ℕ) [NeZero n] (g : Multiplicative (ZMod n)) :
    zmodChar n 0 g = 1 := by
  unfold zmodChar
  simp

private lemma zmodChar_symm (n : ℕ) [NeZero n] (k j : ZMod n) :
    zmodChar n k (Multiplicative.ofAdd j) = zmodChar n j (Multiplicative.ofAdd k) := by
  unfold zmodChar
  simp only [toAdd_ofAdd, mul_comm k.val j.val]

private lemma zmodChar_mul (n : ℕ) [NeZero n] (k : ZMod n)
    (g h : Multiplicative (ZMod n)) :
    zmodChar n k (g * h) = zmodChar n k g * zmodChar n k h := by
  unfold zmodChar
  rw [← Complex.exp_add]
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hval : (Multiplicative.toAdd (g * h)).val =
      ((Multiplicative.toAdd g).val + (Multiplicative.toAdd h).val) % n := by
    rw [toAdd_mul, ZMod.val_add]
  set a := (Multiplicative.toAdd g).val
  set b := (Multiplicative.toAdd h).val
  set q := (a + b) / n
  have hdiv : n * q + (a + b) % n = a + b := Nat.div_add_mod (a + b) n
  have hdiff : ((a + b : ℕ) : ℂ) = (((a + b) % n : ℕ) : ℂ) + (n : ℂ) * (q : ℂ) := by
    have hnat : a + b = (a + b) % n + n * q := by omega
    exact_mod_cast hnat
  have hexp_eq :
      2 * ↑Real.pi * Complex.I * ↑(k.val * a) / ↑n +
      2 * ↑Real.pi * Complex.I * ↑(k.val * b) / ↑n =
      2 * ↑Real.pi * Complex.I * ↑(k.val * ((a + b) % n)) / ↑n +
      ((k.val * q : ℕ) : ℂ) * (2 * ↑Real.pi * Complex.I) := by
    have hab : ((k.val * a : ℕ) : ℂ) + ((k.val * b : ℕ) : ℂ) =
        (k.val : ℂ) * (((a + b) % n : ℕ) : ℂ) + (k.val : ℂ) * ((n : ℂ) * (q : ℂ)) := by
      have : ((k.val * a : ℕ) : ℂ) + ((k.val * b : ℕ) : ℂ) = (k.val : ℂ) * ((a + b : ℕ) : ℂ) := by
        push_cast; ring
      rw [this, hdiff]; ring
    rw [show 2 * ↑Real.pi * Complex.I * ↑(k.val * a) / ↑n +
        2 * ↑Real.pi * Complex.I * ↑(k.val * b) / ↑n =
        2 * ↑Real.pi * Complex.I * (↑(k.val * a) + ↑(k.val * b)) / ↑n by ring]
    rw [hab]
    push_cast
    field_simp [hn]
  rw [hval, hexp_eq, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow,
    mul_one]

private lemma zmodChar_inv (n : ℕ) [NeZero n] (k : ZMod n) (g : Multiplicative (ZMod n)) :
    zmodChar n k g⁻¹ = star (zmodChar n k g) := by
  have h1 : zmodChar n k g * zmodChar n k g⁻¹ = 1 := by
    rw [← zmodChar_mul, mul_inv_cancel, zmodChar_one]
  have h2 : zmodChar n k g * star (zmodChar n k g) = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, zmodChar_norm, one_pow,
      Complex.ofReal_one]
  have hne : zmodChar n k g ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at h1
    exact zero_ne_one h1
  exact mul_left_cancel₀ hne (h1.trans h2.symm)

private lemma zmodChar_sum_eq (n : ℕ) [NeZero n] (k : ZMod n) :
    ∑ g : Multiplicative (ZMod n), zmodChar n k g = if k = 0 then (n : ℂ) else 0 := by
  split_ifs with hk
  · subst hk
    simp [zmodChar_zero, Finset.sum_const, Fintype.card_multiplicative, ZMod.card]
  · let ζ : ℂ := zmodChar n k (Multiplicative.ofAdd (1 : ZMod n))
    have hshift : ζ * ∑ g : Multiplicative (ZMod n), zmodChar n k g =
        ∑ g : Multiplicative (ZMod n), zmodChar n k g := by
      rw [Finset.mul_sum]
      have hterm : ∀ g : Multiplicative (ZMod n),
          ζ * zmodChar n k g = zmodChar n k (g * Multiplicative.ofAdd (1 : ZMod n)) := by
        intro g
        rw [zmodChar_mul, mul_comm]
      simp_rw [hterm]
      exact Fintype.sum_equiv (Equiv.mulRight (Multiplicative.ofAdd (1 : ZMod n))) _ _ fun _ => rfl
    have hζ_ne : ζ ≠ 1 := by
      intro h1
      dsimp only [ζ, zmodChar] at h1
      rw [toAdd_ofAdd] at h1
      have hn_gt : 1 < n := by
        by_contra hle
        have hn1 : n = 1 := by
          have := NeZero.pos n
          omega
        subst hn1
        exact hk (Subsingleton.elim k 0)
      have h1val : (1 : ZMod n).val = 1 := ZMod.val_one_eq_one_mod n ▸ Nat.mod_eq_of_lt hn_gt
      rw [h1val, mul_one] at h1
      set θ : ℝ := 2 * Real.pi * (k.val : ℝ) / (n : ℝ)
      have harg : 2 * ↑Real.pi * Complex.I * (k.val : ℂ) / (n : ℂ) = (θ : ℂ) * Complex.I := by
        dsimp only [θ]; push_cast; ring
      rw [harg] at h1
      have hcos : Real.cos θ = 1 := by
        have := congrArg Complex.re h1
        simpa [Complex.exp_ofReal_mul_I_re] using this
      have hk_pos : 0 < k.val := by
        by_contra h0
        have : k.val = 0 := by omega
        exact hk ((ZMod.val_eq_zero k).mp this)
      have hk_lt : k.val < n := ZMod.val_lt k
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
      have hθ_pos : 0 < θ := by
        dsimp only [θ]
        have hkR : (0 : ℝ) < (k.val : ℝ) := Nat.cast_pos.mpr hk_pos
        positivity
      have hθ_lt : θ < 2 * Real.pi := by
        dsimp only [θ]
        rw [div_lt_iff₀ hn_pos]
        have hkR : (k.val : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hk_lt
        have hpi : 0 < Real.pi := Real.pi_pos
        nlinarith
      by_cases hle : θ ≤ Real.pi
      · have hlt : Real.cos θ < Real.cos 0 :=
          Real.strictAntiOn_cos ⟨le_refl 0, le_of_lt Real.pi_pos⟩ ⟨le_of_lt hθ_pos, hle⟩ hθ_pos
        rw [Real.cos_zero] at hlt
        linarith
      · have h2pi_pos : 0 < 2 * Real.pi - θ := by linarith
        have h2pi_le : 2 * Real.pi - θ ≤ Real.pi := by linarith
        have hlt : Real.cos (2 * Real.pi - θ) < Real.cos 0 :=
          Real.strictAntiOn_cos ⟨le_refl 0, le_of_lt Real.pi_pos⟩
            ⟨le_of_lt h2pi_pos, h2pi_le⟩ h2pi_pos
        rw [Real.cos_two_pi_sub, Real.cos_zero] at hlt
        linarith
    have hmul0 : (ζ - 1) * ∑ g : Multiplicative (ZMod n), zmodChar n k g = 0 := by
      rw [sub_mul, one_mul, hshift, sub_self]
    exact (mul_eq_zero.mp hmul0).resolve_left (sub_ne_zero.mpr hζ_ne)

private lemma zmodChar_orth_g (n : ℕ) [NeZero n] (k j : ZMod n) :
    ∑ g : Multiplicative (ZMod n), zmodChar n k g * star (zmodChar n j g) =
      if k = j then (n : ℂ) else 0 := by
  have hterm : ∀ g : Multiplicative (ZMod n),
      zmodChar n k g * star (zmodChar n j g) = zmodChar n (k - j) g := by
    intro g
    rw [← zmodChar_inv]
    have h1 := zmodChar_mul n (Multiplicative.toAdd g) (Multiplicative.ofAdd k)
      (Multiplicative.ofAdd (-j))
    have hleft : zmodChar n k g = zmodChar n (Multiplicative.toAdd g) (Multiplicative.ofAdd k) := by
      have := zmodChar_symm n k (Multiplicative.toAdd g)
      simpa using this
    have hright : zmodChar n j g⁻¹ =
        zmodChar n (Multiplicative.toAdd g) (Multiplicative.ofAdd (-j)) := by
      have := zmodChar_symm n j (-Multiplicative.toAdd g)
      have h2 := zmodChar_inv n (Multiplicative.toAdd g) (Multiplicative.ofAdd j)
      have h3 : zmodChar n j g = zmodChar n (Multiplicative.toAdd g) (Multiplicative.ofAdd j) := by
        have := zmodChar_symm n j (Multiplicative.toAdd g)
        simpa using this
      rw [zmodChar_inv, h3, ← h2]
      rfl
    have hcomb : zmodChar n (k - j) g =
        zmodChar n (Multiplicative.toAdd g)
          (Multiplicative.ofAdd k * Multiplicative.ofAdd (-j)) := by
      rw [← ofAdd_add, sub_eq_add_neg]
      have := zmodChar_symm n (k + -j) (Multiplicative.toAdd g)
      simpa using this
    rw [hleft, hright, hcomb, h1]
  simp_rw [hterm]
  rw [zmodChar_sum_eq]; simp [sub_eq_zero]

private lemma zmodChar_orth_k (n : ℕ) [NeZero n] (x y : Multiplicative (ZMod n)) :
    ∑ k : ZMod n, star (zmodChar n k y) * zmodChar n k x =
      if x = y then (n : ℂ) else 0 := by
  have hterm : ∀ k : ZMod n, star (zmodChar n k y) * zmodChar n k x =
      zmodChar n (Multiplicative.toAdd x) (Multiplicative.ofAdd k) *
      star (zmodChar n (Multiplicative.toAdd y) (Multiplicative.ofAdd k)) := by
    intro k
    rw [mul_comm]
    congr 1
    · simpa using zmodChar_symm n k (Multiplicative.toAdd x)
    · congr 1
      simpa using zmodChar_symm n k (Multiplicative.toAdd y)
  simp_rw [hterm]
  have hsum := zmodChar_orth_g n (Multiplicative.toAdd x) (Multiplicative.toAdd y)
  have heq : (∑ k : ZMod n,
      zmodChar n (Multiplicative.toAdd x) (Multiplicative.ofAdd k) *
      star (zmodChar n (Multiplicative.toAdd y) (Multiplicative.ofAdd k))) =
      ∑ g : Multiplicative (ZMod n),
      zmodChar n (Multiplicative.toAdd x) g * star (zmodChar n (Multiplicative.toAdd y) g) :=
    Fintype.sum_equiv Multiplicative.ofAdd _ _ fun _ => rfl
  rw [heq, hsum]
  by_cases hxy : x = y
  · subst hxy; simp
  · have hne : Multiplicative.toAdd x ≠ Multiplicative.toAdd y := fun h =>
      hxy (Multiplicative.toAdd.injective h)
    simp [hxy, hne]

private lemma part3 (n : ℕ) [NeZero n]
    (S : Finset (Multiplicative (ZMod n))) (hS : IsSymmGen S) :
    (∀ k : ZMod n, 0 ≤ zmodLaplacianEig n S k) ∧
    (∀ (k : ZMod n) (g : Multiplicative (ZMod n)),
      cayleyLaplacian S (zmodChar n k) g =
        Complex.ofReal (zmodLaplacianEig n S k) * zmodChar n k g) ∧
    (∀ (f : Multiplicative (ZMod n) → ℂ) (x : Multiplicative (ZMod n)),
      ∑ k : ZMod n, zmodFourierCoeff n f k * zmodChar n k x = f x) ∧
    (∀ f : Multiplicative (ZMod n) → ℂ,
      l2NormSq f = ∑ k : ZMod n, ‖zmodFourierCoeff n f k‖ ^ 2) ∧
    (∀ f : Multiplicative (ZMod n) → ℂ,
      dirichletEnergy S f =
        ∑ k : ZMod n, zmodLaplacianEig n S k * ‖zmodFourierCoeff n f k‖ ^ 2) ∧
    (∀ Λ : ℝ, 0 < Λ →
      l2NormSq (fun x : Multiplicative (ZMod n) =>
        (wordDist S x : ℂ) -
          ∑ k ∈ Finset.univ.filter (fun k => zmodLaplacianEig n S k < Λ),
            zmodFourierCoeff n (fun g => (wordDist S g : ℂ)) k * zmodChar n k x) ≤
        (S.card : ℝ) / (2 * Λ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hcardG : Fintype.card (Multiplicative (ZMod n)) = n := by
    rw [Fintype.card_multiplicative, ZMod.card]
  -- (a) Nonnegativity of eigenvalues
  have heig_nn : ∀ k : ZMod n, 0 ≤ zmodLaplacianEig n S k := by
    intro k
    unfold zmodLaplacianEig
    refine Finset.sum_nonneg fun s _ => ?_
    have hre : (zmodChar n k s).re ≤ 1 := by
      calc
        (zmodChar n k s).re ≤ ‖zmodChar n k s‖ := Complex.re_le_norm _
        _ = 1 := zmodChar_norm n k s
    linarith
  -- (b) Eigenfunction equation
  have heig_eq : ∀ (k : ZMod n) (g : Multiplicative (ZMod n)),
      cayleyLaplacian S (zmodChar n k) g =
        Complex.ofReal (zmodLaplacianEig n S k) * zmodChar n k g := by
    intro k g
    unfold cayleyLaplacian
    have hfac : ∑ s ∈ S, (zmodChar n k g - zmodChar n k (g * s)) =
        (∑ s ∈ S, (1 - zmodChar n k s)) * zmodChar n k g := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [zmodChar_mul]; ring
    rw [hfac]
    congr 1
    have hreal : ∑ s ∈ S, (1 - zmodChar n k s) =
        Complex.ofReal (zmodLaplacianEig n S k) := by
      have hsymm : ∑ s ∈ S, zmodChar n k s = ∑ s ∈ S, star (zmodChar n k s) := by
        rw [← sum_inv_symm hS.1 (fun s => zmodChar n k s)]
        exact Finset.sum_congr rfl fun s _ => zmodChar_inv n k s
      have h2 : (2 : ℂ) * ∑ s ∈ S, (1 - zmodChar n k s) =
          (2 : ℂ) * Complex.ofReal (zmodLaplacianEig n S k) := by
        unfold zmodLaplacianEig
        rw [Complex.ofReal_sum]
        have hstep : (2 : ℂ) * ∑ s ∈ S, (1 - zmodChar n k s) =
            (∑ s ∈ S, (1 - zmodChar n k s)) + ∑ s ∈ S, (1 - star (zmodChar n k s)) := by
          simp_rw [Finset.sum_sub_distrib, ← hsymm]
          ring
        rw [hstep, ← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        have hadd : zmodChar n k s + star (zmodChar n k s) =
            2 * Complex.ofReal (zmodChar n k s).re := by
          rw [Complex.star_def, Complex.add_conj]; push_cast; ring
        rw [Complex.ofReal_sub, Complex.ofReal_one]
        linear_combination -hadd
      exact mul_left_cancel₀ two_ne_zero h2
    exact hreal
  -- (c) Fourier inversion
  have hinv : ∀ (f : Multiplicative (ZMod n) → ℂ) (x : Multiplicative (ZMod n)),
      ∑ k : ZMod n, zmodFourierCoeff n f k * zmodChar n k x = f x := by
    intro f x
    unfold zmodFourierCoeff
    have hstep : ∑ k : ZMod n,
        (∑ g : Multiplicative (ZMod n), f g * star (zmodChar n k g)) / (n : ℂ) * zmodChar n k x =
        (∑ g : Multiplicative (ZMod n),
          ∑ k : ZMod n, f g * star (zmodChar n k g) * zmodChar n k x) * (n : ℂ)⁻¹ := by
      simp_rw [div_eq_mul_inv, mul_right_comm _ (n : ℂ)⁻¹]
      rw [← Finset.sum_mul]
      congr 1
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
    rw [hstep]
    have hinner : ∀ g : Multiplicative (ZMod n),
        ∑ k : ZMod n, f g * star (zmodChar n k g) * zmodChar n k x =
          f g * (if x = g then (n : ℂ) else 0) := by
      intro g
      have h1 : ∑ k : ZMod n, f g * star (zmodChar n k g) * zmodChar n k x =
          f g * ∑ k : ZMod n, star (zmodChar n k g) * zmodChar n k x := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by ring
      rw [h1, zmodChar_orth_k]
    simp_rw [hinner, mul_ite, mul_zero]
    rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ _), mul_assoc, mul_inv_cancel₀ hn_ne, mul_one]
  -- Helper: L² inner product in Fourier coordinates
  have hinner_fourier : ∀ (f₁ f₂ : Multiplicative (ZMod n) → ℂ),
      (∑ x : Multiplicative (ZMod n), star (f₁ x) * f₂ x) / (n : ℂ) =
        ∑ k : ZMod n, star (zmodFourierCoeff n f₁ k) * zmodFourierCoeff n f₂ k := by
    intro f₁ f₂
    have hexp : ∑ x : Multiplicative (ZMod n), star (f₁ x) * f₂ x =
        ∑ x : Multiplicative (ZMod n),
          (∑ j : ZMod n, star (zmodFourierCoeff n f₁ j) * star (zmodChar n j x)) *
          (∑ k : ZMod n, zmodFourierCoeff n f₂ k * zmodChar n k x) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← hinv f₁ x, ← hinv f₂ x, star_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [star_mul, mul_comm]
    rw [hexp]
    have hswap : ∑ x : Multiplicative (ZMod n),
        (∑ j : ZMod n, star (zmodFourierCoeff n f₁ j) * star (zmodChar n j x)) *
        (∑ k : ZMod n, zmodFourierCoeff n f₂ k * zmodChar n k x) =
        ∑ j : ZMod n, ∑ k : ZMod n,
          star (zmodFourierCoeff n f₁ j) * zmodFourierCoeff n f₂ k *
          (∑ x : Multiplicative (ZMod n), zmodChar n k x * star (zmodChar n j x)) := by
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      refine Finset.sum_congr rfl fun x _ => by ring
    rw [hswap]
    simp_rw [zmodChar_orth_g, mul_ite, mul_zero]
    have hsimp : ∑ j : ZMod n, ∑ k : ZMod n,
        (if k = j then star (zmodFourierCoeff n f₁ j) * zmodFourierCoeff n f₂ k * (n : ℂ) else 0) =
        (∑ k : ZMod n, star (zmodFourierCoeff n f₁ k) * zmodFourierCoeff n f₂ k) * (n : ℂ) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp
    rw [hsimp, mul_div_cancel_right₀ _ hn_ne]
  -- (d) Plancherel for L²
  have hplanch : ∀ f : Multiplicative (ZMod n) → ℂ,
      l2NormSq f = ∑ k : ZMod n, ‖zmodFourierCoeff n f k‖ ^ 2 := by
    intro f
    have h := congrArg Complex.re (hinner_fourier f f)
    have hL : ((∑ x : Multiplicative (ZMod n), star (f x) * f x) / (n : ℂ)).re = l2NormSq f := by
      have hsum : ∑ x : Multiplicative (ZMod n), star (f x) * f x =
          Complex.ofReal (∑ x : Multiplicative (ZMod n), ‖f x‖ ^ 2) := by
        rw [Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [hsum, ← Complex.ofReal_natCast, ← Complex.ofReal_div, Complex.ofReal_re]
      unfold l2NormSq
      rw [hcardG]
    have hR : (∑ k : ZMod n, star (zmodFourierCoeff n f k) * zmodFourierCoeff n f k).re =
        ∑ k : ZMod n, ‖zmodFourierCoeff n f k‖ ^ 2 := by
      have hsum : ∑ k : ZMod n, star (zmodFourierCoeff n f k) * zmodFourierCoeff n f k =
          Complex.ofReal (∑ k : ZMod n, ‖zmodFourierCoeff n f k‖ ^ 2) := by
        rw [Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [hsum, Complex.ofReal_re]
    rw [hL, hR] at h
    exact h
  -- (e) Plancherel for Dirichlet energy
  have hdir_planch : ∀ f : Multiplicative (ZMod n) → ℂ,
      dirichletEnergy S f =
        ∑ k : ZMod n, zmodLaplacianEig n S k * ‖zmodFourierCoeff n f k‖ ^ 2 := by
    intro f
    rw [green_identity hS.1, hcardG]
    have hfourier_lap : ∀ k : ZMod n,
        zmodFourierCoeff n (cayleyLaplacian S f) k =
          Complex.ofReal (zmodLaplacianEig n S k) * zmodFourierCoeff n f k := by
      intro k
      unfold zmodFourierCoeff
      have hsum : ∑ g : Multiplicative (ZMod n), cayleyLaplacian S f g * star (zmodChar n k g) =
          Complex.ofReal (zmodLaplacianEig n S k) *
            ∑ g : Multiplicative (ZMod n), f g * star (zmodChar n k g) := by
        have hstep : ∑ g : Multiplicative (ZMod n), cayleyLaplacian S f g * star (zmodChar n k g) =
            ∑ g : Multiplicative (ZMod n), star (zmodChar n k g) * cayleyLaplacian S f g := by
          refine Finset.sum_congr rfl fun g _ => mul_comm _ _
        rw [hstep, laplacian_hermitian hS.1 f (zmodChar n k)]
        have heig_sum : ∑ g : Multiplicative (ZMod n),
            star (f g) * cayleyLaplacian S (zmodChar n k) g =
            Complex.ofReal (zmodLaplacianEig n S k) *
              ∑ g : Multiplicative (ZMod n), star (f g) * zmodChar n k g := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun g _ => ?_
          rw [heig_eq k g]; ring
        rw [heig_sum, star_mul, star_sum, Complex.star_def, Complex.conj_ofReal]
        rw [mul_comm, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [← Complex.star_def, star_mul, star_star]; ring
      rw [hsum, mul_div_assoc]
    rw [hinner_fourier f (cayleyLaplacian S f)]
    have hsum : ∑ k : ZMod n, star (zmodFourierCoeff n f k) *
        zmodFourierCoeff n (cayleyLaplacian S f) k =
        Complex.ofReal (∑ k : ZMod n, zmodLaplacianEig n S k * ‖zmodFourierCoeff n f k‖ ^ 2) := by
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hfourier_lap k, Complex.ofReal_mul]
      have hsq : star (zmodFourierCoeff n f k) * zmodFourierCoeff n f k =
          Complex.ofReal (‖zmodFourierCoeff n f k‖ ^ 2) := by
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      calc
        star (zmodFourierCoeff n f k) *
            (Complex.ofReal (zmodLaplacianEig n S k) * zmodFourierCoeff n f k)
          = Complex.ofReal (zmodLaplacianEig n S k) *
              (star (zmodFourierCoeff n f k) * zmodFourierCoeff n f k) := by ring
        _ = Complex.ofReal (zmodLaplacianEig n S k) *
              Complex.ofReal (‖zmodFourierCoeff n f k‖ ^ 2) := by rw [hsq]
    rw [hsum, Complex.ofReal_re]
  -- (f) Low-frequency truncation residual bound
  refine ⟨heig_nn, heig_eq, hinv, hplanch, hdir_planch, ?_⟩
  intro Λ hΛ
  let d_fn : Multiplicative (ZMod n) → ℂ := fun g => (wordDist S g : ℂ)
  let low : Finset (ZMod n) := Finset.univ.filter (fun k => zmodLaplacianEig n S k < Λ)
  let high : Finset (ZMod n) := Finset.univ.filter (fun k => ¬ zmodLaplacianEig n S k < Λ)
  let res : Multiplicative (ZMod n) → ℂ := fun x =>
    d_fn x - ∑ k ∈ low, zmodFourierCoeff n d_fn k * zmodChar n k x
  have hres_eq : ∀ x : Multiplicative (ZMod n),
      res x = ∑ k ∈ high, zmodFourierCoeff n d_fn k * zmodChar n k x := by
    intro x
    dsimp only [res]
    have hsplit : d_fn x = (∑ k ∈ low, zmodFourierCoeff n d_fn k * zmodChar n k x) +
        ∑ k ∈ high, zmodFourierCoeff n d_fn k * zmodChar n k x := by
      rw [← hinv d_fn x, ← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun k => zmodLaplacianEig n S k < Λ)]
    exact sub_eq_of_eq_add' hsplit
  have hres_coeff : ∀ j : ZMod n, zmodFourierCoeff n res j =
      if j ∈ high then zmodFourierCoeff n d_fn j else 0 := by
    intro j
    unfold zmodFourierCoeff
    have hsum : ∑ g : Multiplicative (ZMod n), res g * star (zmodChar n j g) =
        ∑ k ∈ high, zmodFourierCoeff n d_fn k * (if k = j then (n : ℂ) else 0) := by
      have h1 : ∑ g : Multiplicative (ZMod n), res g * star (zmodChar n j g) =
          ∑ g : Multiplicative (ZMod n),
            ∑ k ∈ high, zmodFourierCoeff n d_fn k * (zmodChar n k g * star (zmodChar n j g)) := by
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [hres_eq g, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => by ring
      rw [h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Finset.mul_sum, zmodChar_orth_g]
    rw [hsum]
    by_cases hj : j ∈ high
    · simp [hj, hn_ne]; rfl
    · have h0 : ∑ k ∈ high, zmodFourierCoeff n d_fn k * (if k = j then (n : ℂ) else 0) = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        have hne : k ≠ j := fun h => hj (h ▸ hk)
        simp [hne]
      rw [h0, zero_div, if_neg hj]
  have hl2_res : l2NormSq res = ∑ k ∈ high, ‖zmodFourierCoeff n d_fn k‖ ^ 2 := by
    rw [hplanch res]
    simp_rw [hres_coeff]
    have hfilt : Finset.univ.filter (fun k => k ∈ high) = high := by ext k; simp
    have hstep : ∀ k : ZMod n, ‖if k ∈ high then zmodFourierCoeff n d_fn k else 0‖ ^ 2 =
        if k ∈ high then ‖zmodFourierCoeff n d_fn k‖ ^ 2 else 0 := by
      intro k; split_ifs <;> simp
    simp_rw [hstep, ← Finset.sum_filter, hfilt]
  have hmul_le : Λ * l2NormSq res ≤ dirichletEnergy S d_fn := by
    rw [hl2_res, hdir_planch d_fn, Finset.mul_sum]
    calc
      ∑ k ∈ high, Λ * ‖zmodFourierCoeff n d_fn k‖ ^ 2
        ≤ ∑ k ∈ high, zmodLaplacianEig n S k * ‖zmodFourierCoeff n d_fn k‖ ^ 2 := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hge : Λ ≤ zmodLaplacianEig n S k := not_lt.mp (Finset.mem_filter.mp hk).2
          exact mul_le_mul_of_nonneg_right hge (sq_nonneg _)
      _ ≤ ∑ k : ZMod n, zmodLaplacianEig n S k * ‖zmodFourierCoeff n d_fn k‖ ^ 2 :=
          Finset.sum_le_univ_sum_of_nonneg fun k =>
            mul_nonneg (heig_nn k) (sq_nonneg _)
  have hle : Λ * l2NormSq res ≤ (S.card : ℝ) / 2 :=
    le_trans hmul_le (dirichletEnergy_wordDist_le hS)
  change l2NormSq res ≤ (S.card : ℝ) / (2 * Λ)
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * Λ)]
  linarith

/-! ### Part 4 helpers: Sharpness on even cycles `Multiplicative (ZMod (2 * m))` -/

private lemma part4 (m : ℕ) (hm : 1 ≤ m) :
    let : NeZero (2 * m) := ⟨by omega⟩
    let S : Finset (Multiplicative (ZMod (2 * m))) :=
      {Multiplicative.ofAdd (1 : ZMod (2 * m)), Multiplicative.ofAdd (-1 : ZMod (2 * m))}
    IsSymmGen S ∧
    dirichletEnergy S (fun g => (wordDist S g : ℂ)) = (S.card : ℝ) / 2 := by
  let : NeZero (2 * m) := ⟨by omega⟩
  let S : Finset (Multiplicative (ZMod (2 * m))) :=
    {Multiplicative.ofAdd (1 : ZMod (2 * m)), Multiplicative.ofAdd (-1 : ZMod (2 * m))}
  have hS : IsSymmGen S := by
    constructor
    · intro s hs
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hs ⊢
      rcases hs with rfl | rfl
      · right; rfl
      · left; change Multiplicative.ofAdd (-(-1 : ZMod (2 * m))) = _; rw [neg_neg]
    · intro g
      refine ⟨List.replicate (Multiplicative.toAdd g).val (Multiplicative.ofAdd (1 : ZMod (2 * m))),
        ?_, ?_⟩
      · intro s hs
        rw [List.mem_replicate] at hs
        rw [hs.2]
        simp [S]
      · rw [List.prod_replicate]
        apply Multiplicative.toAdd.injective
        rw [toAdd_pow, toAdd_ofAdd, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
  refine ⟨hS, ?_⟩
  -- Parity invariant: for any word w in S, (toAdd w.prod).val % 2 = w.length % 2
  have hpar_gen : ∀ s ∈ S, (Multiplicative.toAdd s).val % 2 = 1 := by
    intro s hs
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl
    · rw [toAdd_ofAdd, ZMod.val_one_eq_one_mod]
      have h2m : 1 < 2 * m := by omega
      rw [Nat.mod_eq_of_lt h2m]
    · rw [toAdd_ofAdd]
      have h1 : (1 : ZMod (2 * m)) ≠ 0 := by
        intro h0
        have h2m : 1 < 2 * m := by omega
        have hv : (1 : ZMod (2 * m)).val = 1 := ZMod.val_one_eq_one_mod (2 * m) ▸ Nat.mod_eq_of_lt h2m
        rw [h0, ZMod.val_zero] at hv
        omega
      rw [ZMod.neg_val, if_neg h1, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega : 1 < 2 * m)]
      omega
  have hpar_word : ∀ w : List (Multiplicative (ZMod (2 * m))),
      (∀ s ∈ w, s ∈ S) → (Multiplicative.toAdd w.prod).val % 2 = w.length % 2 := by
    intro w hwS
    induction w with
    | nil => simp
    | cons a tl ih =>
      have ha : (Multiplicative.toAdd a).val % 2 = 1 := hpar_gen a (hwS a (by simp))
      have htl : (Multiplicative.toAdd tl.prod).val % 2 = tl.length % 2 :=
        ih fun s hs => hwS s (by simp [hs])
      rw [List.prod_cons, toAdd_mul, ZMod.val_add, List.length_cons]
      have hmod : (((Multiplicative.toAdd a).val + (Multiplicative.toAdd tl.prod).val) % (2 * m)) % 2 =
          ((Multiplicative.toAdd a).val + (Multiplicative.toAdd tl.prod).val) % 2 :=
        Nat.mod_mod_of_dvd _ (dvd_mul_right 2 m)
      rw [hmod]
      omega
  have hpar_dist : ∀ g : Multiplicative (ZMod (2 * m)),
      wordDist S g % 2 = (Multiplicative.toAdd g).val % 2 := by
    intro g
    rcases wordDist_exists hS g with ⟨w, hlen, hwS, hwp⟩
    rw [← hlen, ← hpar_word w hwS, hwp]
  have hunit : ∀ g : Multiplicative (ZMod (2 * m)), ∀ s ∈ S,
      ‖((wordDist S (g * s) : ℂ) - (wordDist S g : ℂ))‖ ^ 2 = 1 := by
    intro g s hs
    have hlip := wordDist_lipschitz hS g hs
    have hne : wordDist S (g * s) ≠ wordDist S g := by
      intro heq
      have h1 := hpar_dist (g * s)
      have h2 := hpar_dist g
      rw [heq, h2] at h1
      rw [toAdd_mul, ZMod.val_add, Nat.mod_mod_of_dvd _ (dvd_mul_right 2 m)] at h1
      have hs1 := hpar_gen s hs
      omega
    have habs : |(wordDist S (g * s) : ℝ) - (wordDist S g : ℝ)| = 1 := by
      have hle : wordDist S (g * s) ≤ wordDist S g + 1 ∧ wordDist S g ≤ wordDist S (g * s) + 1 := by
        have h1' := abs_le.mp hlip
        constructor
        · have : (wordDist S (g * s) : ℝ) ≤ (wordDist S g : ℝ) + 1 := by linarith
          exact_mod_cast this
        · have : (wordDist S g : ℝ) ≤ (wordDist S (g * s) : ℝ) + 1 := by linarith
          exact_mod_cast this
      have hcases : wordDist S (g * s) = wordDist S g + 1 ∨
          wordDist S g = wordDist S (g * s) + 1 := by omega
      rcases hcases with h | h
      · rw [h]; push_cast; norm_num
      · rw [h]; push_cast; norm_num
    have hnorm : ‖((wordDist S (g * s) : ℂ) - (wordDist S g : ℂ))‖ =
        |(wordDist S (g * s) : ℝ) - (wordDist S g : ℝ)| := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_natCast, ← Complex.ofReal_sub,
        Complex.norm_real, Real.norm_eq_abs]
    rw [hnorm, habs, one_pow]
  unfold dirichletEnergy
  have hsum : ∑ g : Multiplicative (ZMod (2 * m)),
      ∑ s ∈ S, ‖((wordDist S (g * s) : ℂ) - (wordDist S g : ℂ))‖ ^ 2 =
      (Fintype.card (Multiplicative (ZMod (2 * m))) : ℝ) * (S.card : ℝ) := by
    calc
      ∑ g : Multiplicative (ZMod (2 * m)),
          ∑ s ∈ S, ‖((wordDist S (g * s) : ℂ) - (wordDist S g : ℂ))‖ ^ 2
        = ∑ _g : Multiplicative (ZMod (2 * m)), ∑ _s ∈ S, (1 : ℝ) :=
          Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun s hs => hunit g s hs
      _ = (Fintype.card (Multiplicative (ZMod (2 * m))) : ℝ) * (S.card : ℝ) := by
          simp [Finset.sum_const, nsmul_eq_mul]
  rw [hsum]
  have hpos : (0 : ℝ) < (Fintype.card (Multiplicative (ZMod (2 * m))) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  field_simp [ne_of_gt hpos]
  rfl

end OMA.S_mo_472790

open OMA.S_mo_472790 in
theorem OMA.solution : type_of% @OMA.S_mo_472790.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro G _ _ _ S hS
    exact ⟨wordDist_one S, wordDist_inv hS, fun g s hs => wordDist_lipschitz hS g hs,
      fun f => green_identity hS.1 f, dirichletEnergy_wordDist_le hS,
      fun g₀ => mean_ge_half_dist hS g₀⟩
  · intro G _ _ _ S hS
    exact part2 S hS
  · intro n _ S hS
    exact part3 n S hS
  · intro m hm
    exact part4 m hm
