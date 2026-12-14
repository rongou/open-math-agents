import OMAStatements.S_mo_316103

namespace OMA.Helper
open OMA.S_mo_316103

lemma card_interval (X : ℕ) : Nat.card (Interval X) = 2 * X - 1 := by
  have e : Interval X ≃ {x // x ∈ Finset.Ioo (-(X:ℤ)) X} :=
    Equiv.subtypeEquivRight (fun x => by simp [Finset.mem_Ioo, abs_lt])
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe, Int.card_Ioo]
  omega

lemma card_box (X Y : ℕ) : Nat.card (Box X Y) = (2 * X - 1) * (2 * Y - 1) := by
  rw [Nat.card_prod, card_interval, card_interval]

lemma card_roots_left {a b : Block} {X Y U V : ℕ} (h : TwoWay a b X Y U V) :
    Nat.card (Roots a b X Y U V) = Nat.card (Box X Y) := by
  apply Nat.card_congr
  refine Equiv.ofBijective (fun r => r.val.1) ⟨?_, ?_⟩
  · rintro ⟨⟨p, q⟩, hr⟩ ⟨⟨p', q'⟩, hr'⟩ hpp
    simp only at hpp
    subst hpp
    have := (h.1 p).unique hr hr'
    subst this
    rfl
  · intro p
    obtain ⟨q, hq, _⟩ := h.1 p
    exact ⟨⟨(p, q), hq⟩, rfl⟩

lemma card_roots_right {a b : Block} {X Y U V : ℕ} (h : TwoWay a b X Y U V) :
    Nat.card (Roots a b X Y U V) = Nat.card (Box U V) := by
  apply Nat.card_congr
  refine Equiv.ofBijective (fun r => r.val.2) ⟨?_, ?_⟩
  · rintro ⟨⟨p, q⟩, hr⟩ ⟨⟨p', q'⟩, hr'⟩ hqq
    simp only at hqq
    subst hqq
    have := (h.2 q).unique hr hr'
    subst this
    rfl
  · intro q
    obtain ⟨p, hp, _⟩ := h.2 q
    exact ⟨⟨(p, q), hp⟩, rfl⟩

lemma elim_of_surj {X : ℕ} {R : Type} (f : R → Interval X) (hf : Function.Surjective f) :
    EliminantBound f := by
  intro P hP hroot
  let Z : Finset ℚ := (Finset.Ioo (-(X:ℤ)) X).map ⟨(Int.cast : ℤ → ℚ), Int.cast_injective⟩
  have hZ : Z.card = 2 * X - 1 := by
    simp only [Z, Finset.card_map, Int.card_Ioo]; omega
  rw [← hZ]
  apply Polynomial.card_le_degree_of_subset_roots
  intro z hz
  simp only [Z, Finset.map_val, Multiset.mem_map, Finset.mem_val, Finset.mem_Ioo] at hz
  obtain ⟨i, hi, rfl⟩ := hz
  obtain ⟨r, hr⟩ := hf ⟨i, abs_lt.mpr hi⟩
  rw [Polynomial.mem_roots hP, Polynomial.IsRoot.def]
  have := hroot r
  rw [hr] at this
  simpa using this

lemma exists_m (C d : ℕ) : ∃ m, 0 < m ∧ C*(m+1)^d < 2^m * 2^m := by
  have h1 := tendsto_pow_const_div_const_pow_of_one_lt d (show (1:ℝ) < 4 by norm_num)
  have h2 : Filter.Tendsto (fun n : ℕ => ((n+1 : ℕ):ℝ)^d / 4^(n+1)) Filter.atTop (nhds 0) :=
    h1.comp (Filter.tendsto_add_atTop_nat 1)
  have h3 := h2.eventually (gt_mem_nhds (show (0:ℝ) < 1/(4*(C+1)) by positivity))
  obtain ⟨m, hm1, hm2⟩ := (h3.and (Filter.eventually_gt_atTop 0)).exists
  refine ⟨m, hm2, ?_⟩
  have h4 : ((C:ℝ)+1) * ((m:ℝ)+1)^d < 4^m := by
    push_cast at hm1
    rw [div_lt_div_iff₀ (by positivity) (by positivity)] at hm1
    rw [pow_succ] at hm1
    nlinarith
  have h45 : (2:ℝ)^m * 2^m = 4^m := by rw [← mul_pow]; norm_num
  have h5 : (C:ℝ) * ((m:ℝ)+1)^d < (2:ℝ)^m * 2^m := by
    rw [h45]
    nlinarith [pow_nonneg (by positivity : (0:ℝ) ≤ m+1) d]
  exact_mod_cast h5

lemma inj_key (m k : ℕ) (x y x' y' : ℤ) (hx : |x| < 2^m) (hx' : |x'| < 2^m)
    (h : x + 2^(3+m*(k+7)) * x * y + 2^(m+1) * y = x' + 2^(3+m*(k+7)) * x' * y' + 2^(m+1) * y') :
    x = x' ∧ y = y' := by
  set t : ℤ := 2^(2+m*(k+6)) with ht
  have hc : (2:ℤ)^(3+m*(k+7)) = 2^(m+1) * t := by
    rw [ht, ← pow_add]; congr 1; ring
  rw [hc] at h
  have ht4 : 4 ≤ t := by
    rw [ht, pow_add]
    have : (1:ℤ) ≤ 2^(m*(k+6)) := one_le_pow₀ (by norm_num)
    nlinarith
  have hB : (2:ℤ)^(m+1) = 2 * 2^m := by ring
  have hxx : x = x' := by
    have hd : (2:ℤ)^(m+1) ∣ x - x' := ⟨y' - y + t * (x' * y' - x * y), by linear_combination h⟩
    have := Int.eq_zero_of_abs_lt_dvd hd (by rw [abs_lt] at hx hx' ⊢; constructor <;> linarith)
    linarith
  subst hxx
  refine ⟨rfl, ?_⟩
  have h2 : (2:ℤ)^(m+1) * ((1 + t * x) * (y - y')) = 0 := by linear_combination h
  rcases mul_eq_zero.mp h2 with h3 | h3
  · exact absurd h3 (by positivity)
  rcases mul_eq_zero.mp h3 with h4 | h4
  · exfalso
    rcases le_or_gt 0 x with h5 | h5
    · nlinarith
    · nlinarith
  · linarith

def blkA (m k : ℕ) : Block := ⟨1, 2^(3+m*(k+7)), 2^(m+1)⟩
def blkB (m k : ℕ) : Block := ⟨-1, -2^(3+m*(k+7)), -2^(m+1)⟩

lemma isRoot_iff (m k : ℕ) {X : ℕ} (p q : Box X X) :
    IsRoot (blkA m k) (blkB m k) p q ↔
      (blkA m k).eval p.1.val p.2.val = (blkA m k).eval q.1.val q.2.val := by
  unfold IsRoot Block.eval blkA blkB
  constructor <;> intro h <;> linarith

lemma twoWay (m k : ℕ) : TwoWay (blkA m k) (blkB m k) (2^m) (2^m) (2^m) (2^m) := by
  have inj : ∀ p q : Box (2^m) (2^m), IsRoot (blkA m k) (blkB m k) p q → p = q := by
    rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ ⟨⟨x', hx'⟩, ⟨y', hy'⟩⟩ h
    rw [isRoot_iff] at h
    simp only [Block.eval, blkA] at h
    push_cast at hx hx'
    obtain ⟨rfl, rfl⟩ := inj_key m k x y x' y' hx hx' (by linarith)
    rfl
  have refl : ∀ p : Box (2^m) (2^m), IsRoot (blkA m k) (blkB m k) p p :=
    fun p => (isRoot_iff m k p p).mpr rfl
  exact ⟨fun p => ⟨p, refl p, fun q hq => (inj p q hq).symm⟩,
    fun q => ⟨q, refl q, fun p hp => inj p q hp⟩⟩

lemma height_eq (m k : ℕ) :
    Height (blkA m k) (blkB m k) (2^m) (2^m) (2^m) (2^m) = 2^(3+m*(k+9)) := by
  have hBA : (blkB m k).height (2^m) (2^m) = (blkA m k).height (2^m) (2^m) := by
    simp [Block.height, blkA, blkB, Int.natAbs_neg]
  have hA : (blkA m k).height (2^m) (2^m) = 2^(3+m*(k+9)) := by
    simp only [Block.height, blkA, Int.natAbs_one, Int.natAbs_pow]
    rw [show Int.natAbs 2 = 2 from rfl]
    have e1 : (2:ℕ)^(3+m*(k+7)) * 2^m * 2^m = 2^(3+m*(k+9)) := by
      rw [← pow_add, ← pow_add]; congr 1; ring
    have e2 : (2:ℕ)^(m+1)*2^m ≤ 2^(3+m*(k+9)) := by
      rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by nlinarith)
    have e3 : 1 * 2^m ≤ 2^(3+m*(k+9)) := by
      rw [one_mul]; exact Nat.pow_le_pow_right (by norm_num) (by nlinarith)
    rw [e1, max_eq_left e2, max_eq_right e3]
  unfold Height
  rw [hBA, hA, max_self]

lemma noSplitQ (α β : ℚ) (hα : α ≠ 0) (hβ : β ≠ 0) : ¬ ∃ u v : Fin 4 → ℚ, ∀ x : Fin 4 → ℚ,
    α * x 0 * x 1 + β * x 2 * x 3 =
      (∑ i, u i * x i) * (∑ i, v i * x i) := by
  rintro ⟨u, v, h⟩
  have g : ∀ a b c e : ℚ, α * a * b + β * c * e =
      (u 0 * a + u 1 * b + u 2 * c + u 3 * e) * (v 0 * a + v 1 * b + v 2 * c + v 3 * e) := by
    intro a b c e
    have := h ![a, b, c, e]
    simpa [Fin.sum_univ_four] using this
  have e0 := g 1 0 0 0
  have e1 := g 0 1 0 0
  have e2 := g 0 0 1 0
  have e3 := g 0 0 0 1
  have e01 := g 1 1 0 0
  have e23 := g 0 0 1 1
  have e02 := g 1 0 1 0
  have e03 := g 1 0 0 1
  ring_nf at e0 e1 e2 e3 e01 e23 e02 e03
  have k0 : u 0 * v 0 = 0 := by linarith
  have k01 : α = u 0 * v 1 + u 1 * v 0 := by linarith
  have k23 : β = u 2 * v 3 + u 3 * v 2 := by linarith
  have k02 : u 0 * v 2 + u 2 * v 0 = 0 := by linarith
  have k03 : u 0 * v 3 + u 3 * v 0 = 0 := by linarith
  rcases mul_eq_zero.mp k0 with hu | hv
  · rw [hu] at k01 k02 k03
    have hv0 : v 0 ≠ 0 := by rintro hv; rw [hv] at k01; simp at k01; exact hα k01
    have hu2 : u 2 = 0 := by
      have : u 2 * v 0 = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_right hv0
    have hu3 : u 3 = 0 := by
      have : u 3 * v 0 = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_right hv0
    rw [hu2, hu3] at k23; simp at k23; exact hβ k23
  · rw [hv] at k01 k02 k03
    have hu0 : u 0 ≠ 0 := by rintro hu; rw [hu] at k01; simp at k01; exact hα k01
    have hv2 : v 2 = 0 := by
      have : u 0 * v 2 = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_left hu0
    have hv3 : v 3 = 0 := by
      have : u 0 * v 3 = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_left hu0
    rw [hv2, hv3] at k23; simp at k23; exact hβ k23

lemma noSplit (a b : Block) (ha : a.mixed ≠ 0) (hb : b.mixed ≠ 0) : NoQuadraticSplit a b :=
  noSplitQ _ _ (by exact_mod_cast ha) (by exact_mod_cast hb)

end OMA.Helper

theorem OMA.solution : type_of% @OMA.S_mo_316103.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b X Y U V h
    have h1 := OMA.Helper.card_roots_left h
    have h2 := OMA.Helper.card_roots_right h
    rw [OMA.Helper.card_box] at h1 h2
    refine ⟨h1, h2, ?_⟩
    rw [Nat.card_prod, OMA.Helper.card_box, OMA.Helper.card_box, ← h1, ← h2, sq]
  · intro a b X Y U V hX hY hU hV h
    refine ⟨OMA.Helper.elim_of_surj _ ?_, OMA.Helper.elim_of_surj _ ?_,
      OMA.Helper.elim_of_surj _ ?_, OMA.Helper.elim_of_surj _ ?_⟩
    · intro x
      have h0 : |(0:ℤ)| < (Y:ℤ) := by simpa using hY
      obtain ⟨q, hq, _⟩ := h.1 (x, ⟨0, h0⟩)
      exact ⟨⟨((x, ⟨0, h0⟩), q), hq⟩, rfl⟩
    · intro y
      have h0 : |(0:ℤ)| < (X:ℤ) := by simpa using hX
      obtain ⟨q, hq, _⟩ := h.1 (⟨0, h0⟩, y)
      exact ⟨⟨((⟨0, h0⟩, y), q), hq⟩, rfl⟩
    · intro u
      have h0 : |(0:ℤ)| < (V:ℤ) := by simpa using hV
      obtain ⟨p, hp, _⟩ := h.2 (u, ⟨0, h0⟩)
      exact ⟨⟨(p, (u, ⟨0, h0⟩)), hp⟩, rfl⟩
    · intro v
      have h0 : |(0:ℤ)| < (U:ℤ) := by simpa using hU
      obtain ⟨p, hp, _⟩ := h.2 (⟨0, h0⟩, v)
      exact ⟨⟨(p, (⟨0, h0⟩, v)), hp⟩, rfl⟩
  · intro k C d
    obtain ⟨m, hm, hmC⟩ := OMA.Helper.exists_m C d
    refine ⟨m, hm, OMA.Helper.blkA m k, OMA.Helper.blkB m k, ?_⟩
    dsimp only
    have hT := OMA.Helper.twoWay m k
    rw [OMA.Helper.height_eq]
    refine ⟨by simp [OMA.S_mo_316103.FullSupport, OMA.Helper.blkA],
      by simp [OMA.S_mo_316103.FullSupport, OMA.Helper.blkB], rfl,
      OMA.Helper.noSplit _ _ (by simp [OMA.Helper.blkA]) (by simp [OMA.Helper.blkB]),
      hT, rfl, ?_, ?_, ?_, ?_, ?_⟩
    · rw [← pow_mul]; exact Nat.pow_lt_pow_right (by norm_num) (by nlinarith)
    · rw [← pow_mul]; exact Nat.pow_lt_pow_right (by norm_num) (by nlinarith)
    · rw [max_self, ← pow_mul]; exact Nat.pow_lt_pow_right (by norm_num) (by nlinarith)
    · rw [max_eq_left (Nat.pow_le_pow_right (by positivity) (by norm_num)), ← pow_mul,
        ← pow_mul, ← pow_mul]
      exact Nat.pow_lt_pow_right (by norm_num) (by nlinarith)
    · rw [OMA.Helper.card_roots_left hT, OMA.Helper.card_box]
      have hp : 1 ≤ 2^m := Nat.one_le_two_pow
      calc C * (m+1)^d < 2^m * 2^m := hmC
        _ ≤ _ := by
          generalize 2^m = P at *
          exact Nat.mul_le_mul (by omega) (by omega)
