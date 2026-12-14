import OMAStatements.S_mo_429662

namespace OMA.Aux
open OMA.S_mo_429662 OMA.S_mo_429662.GrowthInterval OMA.S_mo_429662.GrowthInterval.Answer

lemma nth_range {p : ℕ → ℕ} (hp : StrictMono p) (m : ℕ) :
    Nat.nth (· ∈ Set.range p) m = p m := by
  have hinf : (Set.range p).Infinite := Set.infinite_range_of_injective hp.injective
  have := Nat.nth_comp_of_strictMono (p := (· ∈ Set.range p)) (n := m) hp (fun k hk => hk)
    (fun hfi => absurd hfi hinf)
  rw [← this]
  have h2 : (fun i => p i ∈ Set.range p) = fun _ => True := by
    funext i; simp
  rw [h2, Nat.nth_true]

lemma lt_count_iff {p : ℕ → ℕ} (hp : StrictMono p) (m t : ℕ) :
    m < count (Set.range p) t ↔ p m < t := by
  have hinf : (Set.range p).Infinite := Set.infinite_range_of_injective hp.injective
  classical
  have h := Nat.lt_nth_iff_count_lt (p := fun x => x ∈ Set.range p) hinf (a := m) (b := t)
  rw [nth_range hp] at h
  unfold count
  convert h using 2

lemma deficit_iff {p q : ℕ → ℕ} (hp : StrictMono p) (hq : StrictMono q) :
    deficit (Set.range p) (Set.range q) ↔ ∃ b, ∀ i, p i ≤ q (i + b) := by
  constructor
  · rintro ⟨b, hb⟩
    refine ⟨b, fun i => ?_⟩
    by_contra h
    push Not at h
    have h1 : i + b < count (Set.range q) (q (i + b) + 1) :=
      (lt_count_iff hq _ _).2 (Nat.lt_succ_self _)
    have h2 := hb (q (i + b) + 1)
    have h3 : i < count (Set.range p) (q (i + b) + 1) := by omega
    rw [lt_count_iff hp] at h3
    omega
  · rintro ⟨b, hb⟩
    refine ⟨b, fun t => ?_⟩
    by_contra h
    push Not at h
    set i := count (Set.range p) t
    have h1 : i + b < count (Set.range q) t := h
    rw [lt_count_iff hq] at h1
    have h2 : i < count (Set.range p) t := by
      rw [lt_count_iff hp]; exact lt_of_le_of_lt (hb i) h1
    exact lt_irrefl _ h2

def P (f : Rate) (i : ℕ) : ℕ := i + Nat.log 2 (f (2 ^ i) + 1)

lemma P_strictMono (f : Rate) : StrictMono (P f) := by
  apply strictMono_nat_of_lt_succ
  intro i
  unfold P
  have : Nat.log 2 (f (2 ^ i) + 1) ≤ Nat.log 2 (f (2 ^ (i+1)) + 1) := by
    apply Nat.log_mono_right
    have := f.mono (show 2 ^ i ≤ 2 ^ (i+1) from Nat.pow_le_pow_right (by norm_num) (Nat.le_succ i))
    omega
  omega

lemma positions_eq (f : Rate) : positions f = Set.range (P f) := rfl

lemma log_le_add_of_le {x y k : ℕ} (hy : y ≠ 0) (h : x ≤ 2 ^ k * y) :
    Nat.log 2 x ≤ k + Nat.log 2 y := by
  rcases Nat.eq_zero_or_pos x with hx | hx
  · simp [hx]
  have : x < 2 ^ (k + Nat.log 2 y + 1) := by
    calc x ≤ 2 ^ k * y := h
      _ < 2 ^ k * 2 ^ (Nat.log 2 y + 1) := by
          apply Nat.mul_lt_mul_of_pos_left (Nat.lt_pow_succ_log_self (by norm_num) y)
          positivity
      _ = _ := by rw [← pow_add]; ring_nf
  have := (Nat.log_lt_iff_lt_pow (by norm_num : 1 < 2) (by omega)).2 this
  omega

lemma affineLE_iff (f g : Rate) :
    AffineLE f g ↔ ∃ b, ∀ i, P f i ≤ P g (i + b) := by
  constructor
  · rintro ⟨c, hc, h⟩
    refine ⟨c, fun i => ?_⟩
    unfold P
    have hc2 : 2 * c ≤ 2 ^ c := by
      have := Nat.lt_two_pow_self (n := c)
      rcases c with _ | c
      · omega
      · rw [pow_succ]; have := Nat.lt_two_pow_self (n := c); omega
    have h1 : c * 2 ^ i + c ≤ 2 ^ (i + c) := by
      rw [pow_add]
      have : 1 ≤ 2 ^ i := Nat.one_le_two_pow
      nlinarith
    have h2 : f (2 ^ i) + 1 ≤ 2 ^ c * (g (2 ^ (i + c)) + 1) := by
      have := h (2 ^ i)
      have := g.mono h1
      have : c * g (c * 2 ^ i + c) ≤ c * g (2 ^ (i + c)) := Nat.mul_le_mul_left _ this
      nlinarith
    have := log_le_add_of_le (by omega) h2
    omega
  · rintro ⟨b, hb⟩
    refine ⟨2 ^ (b + 1), by positivity, fun n => ?_⟩
    set i := Nat.log 2 n + 1
    have hn : n ≤ 2 ^ i := (Nat.lt_pow_succ_log_self (by norm_num) n).le
    have hfi := f.mono hn
    have hPi := hb i
    unfold P at hPi
    set G := g (2 ^ (i + b))
    have hlog : Nat.log 2 (f (2 ^ i) + 1) ≤ b + Nat.log 2 (G + 1) := by omega
    have h3 : f (2 ^ i) + 1 < 2 ^ (b + 1) * (G + 1) := by
      calc f (2 ^ i) + 1 < 2 ^ (Nat.log 2 (f (2 ^ i) + 1) + 1) :=
            Nat.lt_pow_succ_log_self (by norm_num) _
        _ ≤ 2 ^ (b + Nat.log 2 (G + 1) + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        _ = 2 ^ (b + 1) * 2 ^ Nat.log 2 (G + 1) := by rw [← pow_add]; ring_nf
        _ ≤ 2 ^ (b + 1) * (G + 1) := Nat.mul_le_mul_left _ (Nat.pow_log_le_self 2 (by omega))
    have h4 : 2 ^ (i + b) ≤ 2 ^ (b + 1) * n + 2 ^ (b + 1) := by
      rcases Nat.eq_zero_or_pos n with h0 | h0
      · subst h0; simp [i]; ring_nf; omega
      · have := Nat.pow_log_le_self 2 (show n ≠ 0 by omega)
        have : 2 ^ (i + b) = 2 ^ (b + 1) * 2 ^ Nat.log 2 n := by
          rw [← pow_add]; congr 1; omega
        rw [this]
        have := Nat.mul_le_mul_left (2 ^ (b + 1)) ‹2 ^ Nat.log 2 n ≤ n›
        generalize 2 ^ (b + 1) = C at *
        omega
    have h5 := g.mono h4
    have : 2 ^ (b + 1) * G ≤ 2 ^ (b + 1) * g (2 ^ (b + 1) * n + 2 ^ (b + 1)) :=
      Nat.mul_le_mul_left _ h5
    nlinarith

def E : Rate := ⟨fun n => 2 ^ n, fun _ _ h => Nat.pow_le_pow_right (by norm_num) h⟩

lemma below_iff_E (f : Rate) : below f ↔ AffineLE f E := Iff.rfl

lemma E_P (j : ℕ) : P E j = j + 2 ^ j := by
  unfold P
  congr 1
  apply Nat.log_eq_of_pow_le_of_lt_pow
  · show 2 ^ 2 ^ j ≤ 2 ^ 2 ^ j + 1; omega
  · show 2 ^ 2 ^ j + 1 < 2 ^ (2 ^ j + 1)
    have : 2 ≤ 2 ^ 2 ^ j := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ 2 ^ j := Nat.pow_le_pow_right (by norm_num) Nat.one_le_two_pow
    rw [pow_succ]; omega

lemma below_iff_P (f : Rate) : below f ↔ ∃ b, ∀ i, P f i ≤ 2 ^ (i + b) := by
  rw [below_iff_E, affineLE_iff]
  constructor
  · rintro ⟨b, hb⟩
    refine ⟨b + 1, fun i => ?_⟩
    have := hb i
    rw [E_P] at this
    have h2 := Nat.lt_two_pow_self (n := i + b)
    rw [show i + (b + 1) = (i + b) + 1 by omega, pow_succ]
    omega
  · rintro ⟨b, hb⟩
    refine ⟨b, fun i => ?_⟩
    rw [E_P]; have := hb i; omega

lemma pow2_strictMono : StrictMono (fun i : ℕ => 2 ^ i) :=
  fun _ _ h => Nat.pow_lt_pow_right (by norm_num) h

lemma below_iff_deficit (f : Rate) :
    below f ↔ deficit (positions f) (Set.range (fun i : ℕ => 2 ^ i)) := by
  rw [positions_eq, deficit_iff (P_strictMono f) pow2_strictMono, below_iff_P]

lemma fromPositions_mono {u : ℕ → ℕ} (hu : StrictMono u) : Monotone (fromPositions u) := by
  intro n m h
  unfold fromPositions
  have h1 : Nat.log 2 n ≤ Nat.log 2 m := Nat.log_mono_right h
  have h2 := hu.add_le_nat (Nat.log 2 m - Nat.log 2 n) (Nat.log 2 n)
  rw [Nat.sub_add_cancel h1] at h2
  have : 2 ^ (u (Nat.log 2 n) - Nat.log 2 n) ≤ 2 ^ (u (Nat.log 2 m) - Nat.log 2 m) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

def fromRate (u : ℕ → ℕ) (hu : StrictMono u) : Rate := ⟨fromPositions u, fromPositions_mono hu⟩

lemma P_fromRate {u : ℕ → ℕ} (hu : StrictMono u) : P (fromRate u hu) = u := by
  funext i
  show i + Nat.log 2 (fromPositions u (2 ^ i) + 1) = u i
  unfold fromPositions
  rw [Nat.log_pow (by norm_num), Nat.sub_add_cancel Nat.one_le_two_pow, Nat.log_pow (by norm_num)]
  have : i ≤ u i := hu.id_le i
  omega

lemma finite2 (u : ℕ → ℕ) (hu : StrictMono u)
    (hd : deficit (Set.range u) (Set.range (fun i : ℕ => 2 ^ i))) :
    ∃ f : Rate, below f ∧ f.toFun = fromPositions u ∧ positions f = Set.range u := by
  refine ⟨fromRate u hu, ?_, rfl, ?_⟩
  · rw [below_iff_deficit, positions_eq, P_fromRate]; exact hd
  · rw [positions_eq, P_fromRate]

theorem order_desc : OrderDescription := by
  refine ⟨fun f g _ _ => ?_, fun A hA hd => ?_, below_iff_deficit⟩
  · rw [affineLE_iff, positions_eq, positions_eq, deficit_iff (P_strictMono f) (P_strictMono g)]
  · classical
    have hinf : (Set.ofPred (· ∈ A)).Infinite := hA
    have hu := Nat.nth_strictMono hinf
    have hr : Set.range (Nat.nth (· ∈ A)) = A := Nat.range_nth_of_infinite hinf
    rw [← hr] at hd
    obtain ⟨f, hf, -, hp⟩ := finite2 _ hu hd
    exact ⟨f, hf, hp.trans hr⟩

lemma markTest_iff (f : Rate) (t : ℕ) : markTest f t = true ↔ t ∈ positions f := by
  unfold markTest
  rw [positions_eq, decide_eq_true_iff]
  constructor
  · rintro ⟨i, hi⟩; exact ⟨i, hi⟩
  · rintro ⟨i, hi⟩
    refine ⟨⟨i, ?_⟩, hi⟩
    have : i ≤ P f i := Nat.le_add_right _ _
    unfold P at hi; omega

def trunc (f g : Rate) (N : ℕ) : Rate :=
  ⟨fun n => if n ≤ N then f n else max (f N) (g n), by
    intro a b h
    simp only
    split_ifs with h1 h2 h2
    · exact f.mono h
    · exact le_max_of_le_left (f.mono h1)
    · omega
    · exact max_le_max le_rfl (g.mono h)⟩

lemma affineLE_add {f g : Rate} (hf : below f) (hg : below g) (h : Rate)
    (hle : ∀ n, h n ≤ f n + g n) : below h := by
  obtain ⟨c1, hc1, h1⟩ := hf
  obtain ⟨c2, hc2, h2⟩ := hg
  refine ⟨c1 + c2, by omega, fun n => ?_⟩
  have e1 : 2 ^ (c1 * n + c1) ≤ 2 ^ ((c1 + c2) * n + (c1 + c2)) :=
    Nat.pow_le_pow_right (by norm_num) (by nlinarith)
  have e2 : 2 ^ (c2 * n + c2) ≤ 2 ^ ((c1 + c2) * n + (c1 + c2)) :=
    Nat.pow_le_pow_right (by norm_num) (by nlinarith)
  have := h1 n; have := h2 n; have := hle n
  show h n ≤ (c1 + c2) * 2 ^ ((c1 + c2) * n + (c1 + c2)) + (c1 + c2)
  nlinarith

theorem finite_desc : FiniteDescription := by
  refine ⟨fun f t _ => markTest_iff f t, finite2, ?_, ?_⟩
  · intro L _ q hq f g hf hg h1 h2
    have e1 : AffineLE f g := (order_desc.1 f g hf hg).2 h1
    have e2 : AffineLE g f := (order_desc.1 g f hg hf).2 h2
    exact le_antisymm (hq f g hf hg e1) (hq g f hg hf e2)
  · intro f g N hf hg
    refine ⟨trunc f g N, ?_, fun n hn => if_pos hn, ?_, ?_⟩
    · apply affineLE_add hf hg
      intro n
      show (if n ≤ N then f n else max (f N) (g n)) ≤ f n + g n
      split_ifs with h
      · omega
      · have := f.mono (show N ≤ n by omega); omega
    · refine ⟨f N + 1, by omega, fun n => ?_⟩
      show (if n ≤ N then f n else max (f N) (g n)) ≤ _
      have := g.mono (show n ≤ (f N + 1) * n + (f N + 1) by nlinarith)
      split_ifs with h
      · have := f.mono h; nlinarith
      · rw [max_le_iff]; constructor <;> nlinarith
    · refine ⟨g N + 1, by omega, fun n => ?_⟩
      show g n ≤ (g N + 1) * (if _ ≤ N then f _ else max (f N) (g _)) + (g N + 1)
      by_cases h : n ≤ N
      · have := g.mono h
        exact le_trans (by omega : g n ≤ g N + 1) (Nat.le_add_left _ _)
      · have hm : n ≤ (g N + 1) * n + (g N + 1) := by nlinarith
        have := g.mono hm
        rw [if_neg (by omega)]
        have := le_max_right (f N) (g ((g N + 1) * n + (g N + 1)))
        nlinarith

def a1 (i : ℕ) : ℕ := 4 ^ Nat.log 4 i
def a2 (i : ℕ) : ℕ := 2 * 4 ^ Nat.log 4 (i / 2)

lemma a1_mono : Monotone a1 := fun _ _ h =>
  Nat.pow_le_pow_right (by norm_num) (Nat.log_mono_right h)
lemma a2_mono : Monotone a2 := fun _ _ h =>
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (Nat.log_mono_right (Nat.div_le_div_right h)))

lemma sm_of_mono {a : ℕ → ℕ} (ha : Monotone a) : StrictMono (fun i => i + a i) := by
  apply strictMono_nat_of_lt_succ
  intro i; have := ha (show i ≤ i + 1 by omega); show i + a i < (i+1) + a (i+1); omega

lemma pow_log_le' {y m : ℕ} (h : y < 4 ^ (m + 1)) : 4 ^ Nat.log 4 y ≤ 4 ^ m := by
  rcases Nat.eq_zero_or_pos y with h0 | h0
  · simp [h0]; exact Nat.one_le_pow _ _ (by norm_num)
  · apply Nat.pow_le_pow_right (by norm_num)
    have := Nat.log_lt_of_lt_pow (by omega) h
    omega

lemma a1_le (i : ℕ) : a1 i ≤ i + 1 := by
  unfold a1
  rcases Nat.eq_zero_or_pos i with h0 | h0
  · simp [h0]
  · have := Nat.pow_log_le_self 4 (show i ≠ 0 by omega); omega

lemma a2_le (i : ℕ) : a2 i ≤ i + 2 := by
  unfold a2
  rcases Nat.eq_zero_or_pos (i / 2) with h0 | h0
  · simp [h0]
  · have := Nat.pow_log_le_self 4 (show i / 2 ≠ 0 by omega); omega

lemma below_of_le {a : ℕ → ℕ} (ha : Monotone a) (hle : ∀ i, a i ≤ i + 2) :
    below (fromRate _ (sm_of_mono ha)) := by
  rw [below_iff_P, P_fromRate]
  refine ⟨2, fun i => ?_⟩
  have := hle i
  have := Nat.lt_two_pow_self (n := i)
  show i + a i ≤ 2 ^ (i + 2)
  rw [pow_add]; omega

lemma incomparable : ∃ f g : Rate, below f ∧ below g ∧ ¬ AffineLE f g ∧ ¬ AffineLE g f := by
  refine ⟨fromRate _ (sm_of_mono a1_mono), fromRate _ (sm_of_mono a2_mono),
    below_of_le a1_mono (fun i => by have := a1_le i; omega), below_of_le a2_mono a2_le, ?_, ?_⟩
  · rw [affineLE_iff, P_fromRate, P_fromRate]
    rintro ⟨b, hb⟩
    have h := hb (4 ^ (b + 1))
    beta_reduce at h
    have hbl : b < 4 ^ b := Nat.lt_pow_self (by norm_num)
    have e1 : a1 (4 ^ (b + 1)) = 4 ^ (b + 1) := by unfold a1; rw [Nat.log_pow (by norm_num)]
    have e2 : a2 (4 ^ (b + 1) + b) ≤ 2 * 4 ^ b := by
      unfold a2
      apply Nat.mul_le_mul_left
      apply pow_log_le'
      rw [pow_succ]; omega
    rw [e1] at h
    have h4 : 4 ^ (b + 1) = 4 ^ b * 4 := pow_succ _ _
    omega
  · rw [affineLE_iff, P_fromRate, P_fromRate]
    rintro ⟨b, hb⟩
    have h := hb (2 * 4 ^ b)
    beta_reduce at h
    have hbl : b < 4 ^ b := Nat.lt_pow_self (by norm_num)
    have e1 : a2 (2 * 4 ^ b) = 2 * 4 ^ b := by
      unfold a2; rw [Nat.mul_div_cancel_left _ (by norm_num), Nat.log_pow (by norm_num)]
    have e2 : a1 (2 * 4 ^ b + b) ≤ 4 ^ b := by
      unfold a1
      apply pow_log_le'
      rw [pow_succ]; omega
    rw [e1] at h
    omega

def Bdd (f : Rate) : Prop := ∃ C, ∀ n, f n ≤ C

noncomputable def Hb (f : Rate) : Bool := by classical exact decide (¬ Bdd f)

lemma Hb_eq (f : Rate) : Hb f = true ↔ ¬ Bdd f := by
  unfold Hb; simp

lemma bdd_max (f g : Rate) : Bdd (f.pointwiseMax g) ↔ Bdd f ∧ Bdd g := by
  constructor
  · rintro ⟨C, hC⟩
    exact ⟨⟨C, fun n => le_trans (le_max_left _ _) (hC n)⟩,
      ⟨C, fun n => le_trans (le_max_right _ _) (hC n)⟩⟩
  · rintro ⟨⟨C, hC⟩, ⟨D, hD⟩⟩
    exact ⟨max C D, fun n => max_le_max (hC n) (hD n)⟩

lemma bdd_min (f g : Rate) : Bdd (f.pointwiseMin g) ↔ Bdd f ∨ Bdd g := by
  constructor
  · rintro ⟨C, hC⟩
    by_contra h
    push Not at h
    obtain ⟨h1, h2⟩ := h
    simp only [Bdd, not_exists, not_forall, not_le] at h1 h2
    obtain ⟨n1, hn1⟩ := h1 C
    obtain ⟨n2, hn2⟩ := h2 C
    have := hC (max n1 n2)
    have a := f.mono (le_max_left n1 n2)
    have b := g.mono (le_max_right n1 n2)
    have : min (f (max n1 n2)) (g (max n1 n2)) ≤ C := this
    rw [min_le_iff] at this
    omega
  · rintro (⟨C, hC⟩ | ⟨C, hC⟩)
    · exact ⟨C, fun n => le_trans (min_le_left _ _) (hC n)⟩
    · exact ⟨C, fun n => le_trans (min_le_right _ _) (hC n)⟩

lemma Hb_cases (f : Rate) : (Hb f = true ∧ ¬ Bdd f) ∨ (Hb f = false ∧ Bdd f) := by
  by_cases h : Bdd f
  · right; refine ⟨?_, h⟩; unfold Hb; simp [h]
  · left; exact ⟨(Hb_eq f).2 h, h⟩

theorem chain_desc : ChainDescription := by
  refine ⟨⟨Hb, ?_, ?_⟩, ?_⟩
  · intro f g _ _
    refine ⟨fun h => ?_, ?_, ?_⟩
    · rcases Hb_cases g with ⟨hg, -⟩ | ⟨hg, ⟨C, hC⟩⟩
      · rw [hg]; exact Bool.le_true _
      · obtain ⟨c, hc, hfg⟩ := h
        have : Bdd f := ⟨c * C + c, fun n => le_trans (hfg n)
          (by have := hC (c * n + c); nlinarith)⟩
        rcases Hb_cases f with ⟨_, hf⟩ | ⟨hf, -⟩
        · exact absurd this hf
        · rw [hf, hg]
    · rcases Hb_cases f with ⟨hf, bf⟩ | ⟨hf, bf⟩ <;>
      rcases Hb_cases g with ⟨hg, bg⟩ | ⟨hg, bg⟩ <;>
      rcases Hb_cases (f.pointwiseMax g) with ⟨hm, bm⟩ | ⟨hm, bm⟩ <;>
      rw [bdd_max] at bm <;> simp_all
    · rcases Hb_cases f with ⟨hf, bf⟩ | ⟨hf, bf⟩ <;>
      rcases Hb_cases g with ⟨hg, bg⟩ | ⟨hg, bg⟩ <;>
      rcases Hb_cases (f.pointwiseMin g) with ⟨hm, bm⟩ | ⟨hm, bm⟩ <;>
      rw [bdd_min] at bm <;> simp_all
  · intro b
    cases b
    · refine ⟨⟨fun _ => 0, fun _ _ _ => le_rfl⟩, ⟨1, by norm_num, fun n => Nat.zero_le _⟩, ?_⟩
      rcases Hb_cases ⟨fun _ => 0, fun _ _ _ => le_rfl⟩ with ⟨_, h⟩ | ⟨h, _⟩
      · exact absurd ⟨0, fun _ => le_rfl⟩ h
      · exact h
    · refine ⟨⟨fun n => n, fun _ _ h => h⟩, ⟨1, by norm_num, fun n => ?_⟩, ?_⟩
      · show n ≤ 1 * 2 ^ (1 * n + 1) + 1
        have := Nat.lt_two_pow_self (n := 1 * n + 1); omega
      · rcases Hb_cases ⟨fun n => n, fun _ _ h => h⟩ with ⟨h, _⟩ | ⟨_, ⟨C, hC⟩⟩
        · exact h
        · exact absurd (hC (C + 1)) (by show ¬ C + 1 ≤ C; omega)
  · intro L _ H hH
    obtain ⟨f, g, hf, hg, hfg, hgf⟩ := incomparable
    have hm : below (f.pointwiseMin g) := by
      obtain ⟨c, hc, h⟩ := hf
      exact ⟨c, hc, fun n => le_trans (min_le_left _ _) (h n)⟩
    have hmin := (hH f g hf hg).2.2
    rcases le_total (H f) (H g) with hle | hle
    · refine ⟨f.pointwiseMin g, f, hm, hf, ⟨1, by norm_num, fun n => ?_⟩, ?_, ?_⟩
      · have := f.mono (show n ≤ 1 * n + 1 by omega)
        have := min_le_left (f n) (g n)
        show min (f n) (g n) ≤ _
        omega
      · rintro ⟨c, hc, h⟩
        exact hfg ⟨c, hc, fun n => le_trans (h n)
          (by have := min_le_right (f (c * n + c)) (g (c * n + c))
              show c * min _ _ + c ≤ _
              nlinarith)⟩
      · rw [hmin, min_eq_left hle]
    · refine ⟨f.pointwiseMin g, g, hm, hg, ⟨1, by norm_num, fun n => ?_⟩, ?_, ?_⟩
      · have := g.mono (show n ≤ 1 * n + 1 by omega)
        have := min_le_right (f n) (g n)
        show min (f n) (g n) ≤ _
        omega
      · rintro ⟨c, hc, h⟩
        exact hgf ⟨c, hc, fun n => le_trans (h n)
          (by have := min_le_left (f (c * n + c)) (g (c * n + c))
              show c * min _ _ + c ≤ _
              nlinarith)⟩
      · rw [hmin, min_eq_right hle]

section Cheeger
open OMA.S_mo_429662.GrowthInterval.Consistency
open OMA.S_mo_429662.GrowthInterval.Cheeger.GraphCuts
open OMA.S_mo_429662.GrowthInterval.Cheeger.Realization (decodeSet)

lemma run_bind' {α β : Type} (a : ℕ → ℕ) (q : Query α) (f : α → Query β) :
    (q.bind f).run a = (f (q.run a)).run a := by
  induction q with
  | pure x => rfl
  | read i next ih => exact ih (a i)

lemma run_bind {α β : Type} (a : ℕ → ℕ) (q : Query α) (f : α → Query β) :
    (q >>= f).run a = (f (q.run a)).run a := run_bind' a q f

lemma run_readList (a : ℕ → ℕ) : ∀ (L : List ℕ) (j : ℕ),
    (readList L).run a j = if j ∈ L then a j else 0
  | [], j => by simp [readList]; rfl
  | i :: tail, j => by
    rw [readList, run_bind, run_bind]
    show (if j = i then a i else (readList tail).run a j) = _
    rw [run_readList a tail j]
    by_cases h1 : j = i
    · subst h1; simp
    · by_cases h2 : j ∈ tail <;> simp [h1, h2]

lemma decodeSet_encode (L : List ℕ) : decodeSet (Encodable.encode L) = L.toFinset := by
  simp [decodeSet]

lemma decodeSet_finset (A : Finset ℕ) : decodeSet (Encodable.encode A.toList) = A := by
  rw [decodeSet_encode, Finset.toList_toFinset]

lemma sample_congr (a a' : ℕ → ℕ) (A T : Finset ℕ) (h : ∀ i ∈ keys A T, a' i = a i) :
    sample a' A T = sample a A T := by
  unfold sample
  refine Finset.sum_congr rfl (fun x hx => congrArg Finset.card (Finset.filter_congr ?_))
  intro y hy
  rw [h (edgeKey x y) (by simp only [keys, Finset.mem_union, Finset.mem_biUnion, Finset.mem_image]; exact Or.inr ⟨x, hx, y, hy, rfl⟩)]

lemma testAt_congr (a a' : ℕ → ℕ) (k v : ℕ) (A T : Finset ℕ) (h : ∀ i ∈ keys A T, a' i = a i) :
    testAt a' k v A T = testAt a k v A T := by
  have hd : ∀ x ∈ A ∪ T, a' (domainKey x) = a (domainKey x) := fun x hx =>
    h _ (by simp only [keys, Finset.mem_union, Finset.mem_image]; exact Or.inl ⟨x, by simpa using hx, rfl⟩)
  unfold testAt
  rw [sample_congr a a' A T h]
  congr 1
  apply propext
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨h1, h2, fun x hx => by rw [← hd x (Finset.mem_union_left _ hx)]; exact h3 x hx, fun hT => h4 ?_⟩
    intro y hy; rw [hd y (Finset.mem_union_right _ hy)]; exact hT y hy
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨h1, h2, fun x hx => by rw [hd x (Finset.mem_union_left _ hx)]; exact h3 x hx, fun hT => h4 ?_⟩
    intro y hy; rw [← hd y (Finset.mem_union_right _ hy)]; exact hT y hy

lemma run_checkQuery (a : ℕ → ℕ) (k v : ℕ) (A T : Finset ℕ) :
    (checkQuery k v A T).run a = testAt a k v A T := by
  unfold checkQuery
  rw [run_bind]
  show testAt ((readList _).run a) k v A T = _
  apply testAt_congr
  intro i hi
  rw [run_readList, if_pos (by simpa using hi)]

lemma run_cutTest (W : ℕ → ℕ → Bool) (a : ℕ → ℕ) (k v j t : ℕ) :
    (cutTest W k v j t).run a = if W k v = true then
      testAt a k v (decodeSet (a (witnessKey k v))) (decodeSet t)
      else !testAt a k v (decodeSet j) (decodeSet (a (counterKey k v j))) := by
  unfold cutTest
  split_ifs with h
  · rw [run_bind]; exact run_checkQuery _ _ _ _ _
  · rw [run_bind, run_bind, run_checkQuery]; rfl

lemma cutTests_pair (W : ℕ → ℕ → Bool) (k v j t : ℕ) :
    cutTests W (Nat.pair k (Nat.pair v (Nat.pair j t))) = cutTest W k v j t := by
  simp [cutTests, Nat.unpair_pair]

def Realizes (a : ℕ → ℕ) (W : ℕ → ℕ → Bool) : Prop := ∀ i, (cutTests W i).run a = true

lemma realizes_iff (a : ℕ → ℕ) (W : ℕ → ℕ → Bool) :
    Realizes a W ↔ ∀ k v j t, (cutTest W k v j t).run a = true := by
  constructor
  · intro h k v j t; rw [← cutTests_pair]; exact h _
  · intro h i; exact h _ _ _ _

lemma run_congr {α : Type} (b : ℕ → ℕ) (q : Query α) : ∀ (a a' : ℕ → ℕ),
    (∀ i < q.radius b, a i = a' i ∧ a i ≤ b i) → q.run a = q.run a' := by
  induction q with
  | pure x => intro _ _ _; rfl
  | read i next ih =>
    intro a a' h
    have hi := h i (by simp [Query.radius])
    have hr : (next (a i)).radius b ≤ (Query.read i next).radius b := by
      simp only [Query.radius]
      exact le_trans (Finset.le_sup (f := fun j => (next j).radius b)
        (Finset.mem_range.2 (Nat.lt_succ_of_le hi.2))) (le_max_right _ _)
    show (next (a i)).run a = (next (a' i)).run a'
    rw [← hi.1]
    exact ih (a i) a a' (fun i' hi' => h i' (lt_of_lt_of_le hi' hr))

lemma finitePass_of_realizes (a : ℕ → ℕ) (W : ℕ → ℕ → Bool) (h : Realizes a W) (n : ℕ) :
    FinitePass (cutTests W) a n := by
  refine ⟨fun i => ⟨a i, Nat.lt_succ_self _⟩, fun j => ?_⟩
  rw [← h j]
  symm
  apply run_congr a
  intro i hi
  refine ⟨?_, le_rfl⟩
  have : i < prefixLength (cutTests W) a n :=
    lt_of_lt_of_le hi (Finset.le_sup (f := fun j => (cutTests W j).radius a)
      (Finset.mem_range.2 j.2))
  simp [padded, this]

lemma run_continuous (b : ℕ → ℕ) (q : Query Bool) :
    Continuous (fun x : ((i : ℕ) → Fin (b i + 1)) => q.run (fun i => (x i : ℕ))) := by
  induction q with
  | pure x => exact continuous_const
  | read i next ih =>
    have h1 : Continuous (fun p : Fin (b i + 1) × ((i : ℕ) → Fin (b i + 1)) =>
        (next (p.1 : ℕ)).run (fun i => (p.2 i : ℕ))) := by
      rw [continuous_prod_of_discrete_left]
      intro c; exact ih c
    have h2 : Continuous (fun x : ((i' : ℕ) → Fin (b i' + 1)) =>
        ((x i, x) : Fin (b i + 1) × ((i' : ℕ) → Fin (b i' + 1)))) :=
      (continuous_apply i).prodMk continuous_id
    exact h1.comp h2

lemma exists_realizes (W : ℕ → ℕ → Bool) (b : ℕ → ℕ)
    (h : ∀ n, FinitePass (cutTests W) b n) : ∃ a, Realizes a W := by
  let X := (i : ℕ) → Fin (b i + 1)
  let t : ℕ → Set X := fun n => ⋂ j : Fin n,
    (fun x : X => (cutTests W j).run (fun i => (x i : ℕ))) ⁻¹' {true}
  have hcl : ∀ n, IsClosed (t n) := fun n =>
    isClosed_iInter (fun j => (isClosed_discrete _).preimage (run_continuous b _))
  have hne : ∀ n, (t n).Nonempty := by
    intro n
    obtain ⟨p, hp⟩ := h n
    let x : X := fun i => if hi : i < prefixLength (cutTests W) b n then p ⟨i, hi⟩ else 0
    have hx : (fun i => (x i : ℕ)) = padded p := by
      funext i; simp only [x, padded]; split_ifs <;> rfl
    refine ⟨x, ?_⟩
    simp only [t, Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff]
    intro j; rw [hx]; exact hp j
  have hdec : ∀ n, t (n + 1) ⊆ t n := by
    intro n x hx
    simp only [t, Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff] at hx ⊢
    intro j; exact hx ⟨j, by omega⟩
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed t hdec hne
    (hcl 0).isCompact hcl
  refine ⟨fun i => (x i : ℕ), fun i => ?_⟩
  have := Set.mem_iInter.1 hx (i + 1)
  simp only [t, Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff] at this
  exact this ⟨i, by omega⟩

noncomputable def sampleP (adj : ℕ → ℕ → Prop) (A T : Finset ℕ) : ℕ := by
  classical exact A.sum fun x => (T.filter fun y => y ∉ A ∧ x ≠ y ∧ adj x y).card

def cutN (Dom : Set ℕ) (adj : ℕ → ℕ → Prop) (k v : ℕ) : Prop :=
  ∃ A : Finset ℕ, A.Nonempty ∧ A.card ≤ v ∧ (∀ x ∈ A, x ∈ Dom) ∧
    ∀ T : Finset ℕ, (∀ y ∈ T, y ∈ Dom) → k * sampleP adj A T ≤ A.card

noncomputable def edgeVal (adj : ℕ → ℕ → Prop) (p q : ℕ) : ℕ := by
  classical exact if adj p q then 1 else 0

noncomputable def domVal (Dom : Set ℕ) (x : ℕ) : ℕ := by
  classical exact if x ∈ Dom then 1 else 0

noncomputable def witVal (Dom : Set ℕ) (adj : ℕ → ℕ → Prop) (k v : ℕ) : ℕ := by
  classical exact if h : cutN Dom adj k v then Encodable.encode h.choose.toList else 0

noncomputable def cntVal (Dom : Set ℕ) (adj : ℕ → ℕ → Prop) (k j : ℕ) : ℕ := by
  classical exact if h : ∃ T : Finset ℕ, (∀ y ∈ T, y ∈ Dom) ∧
      (decodeSet j).card < k * sampleP adj (decodeSet j) T then
    Encodable.encode h.choose.toList else 0

noncomputable def mkA' (Dom : Set ℕ) (adj : ℕ → ℕ → Prop) : ℕ → ℕ → ℕ
  | 0, x => domVal Dom x
  | 1, p => edgeVal adj p.unpair.1 p.unpair.2
  | 2, p => witVal Dom adj p.unpair.1 p.unpair.2
  | _ + 3, p => cntVal Dom adj p.unpair.1 p.unpair.2.unpair.2

noncomputable def mkA (Dom : Set ℕ) (adj : ℕ → ℕ → Prop) (n : ℕ) : ℕ :=
  mkA' Dom adj n.unpair.1 n.unpair.2

lemma mkA_domain (Dom : Set ℕ) (adj : ℕ → ℕ → Prop) (x : ℕ) :
    0 < mkA Dom adj (domainKey x) ↔ x ∈ Dom := by
  simp only [mkA, domainKey, Nat.unpair_pair, mkA', domVal]
  split_ifs with h <;> simp [h]

lemma mkA_edge (Dom : Set ℕ) (adj : ℕ → ℕ → Prop) (hs : ∀ x y, adj x y → adj y x) (x y : ℕ) :
    0 < mkA Dom adj (edgeKey x y) ↔ adj x y := by
  simp only [mkA, edgeKey, Nat.unpair_pair, mkA', edgeVal]
  have : adj (min x y) (max x y) ↔ adj x y := by
    rcases le_total x y with h | h
    · rw [min_eq_left h, max_eq_right h]
    · rw [min_eq_right h, max_eq_left h]; exact ⟨hs _ _, hs _ _⟩
  split_ifs with h <;> simp_all

lemma mkA_witness (Dom : Set ℕ) (adj : ℕ → ℕ → Prop) (k v : ℕ) (h : cutN Dom adj k v) :
    decodeSet (mkA Dom adj (witnessKey k v)) = h.choose := by
  have : mkA Dom adj (witnessKey k v) = Encodable.encode h.choose.toList := by
    show mkA' Dom adj (Nat.pair 2 (Nat.pair k v)).unpair.1 (Nat.pair 2 (Nat.pair k v)).unpair.2 = _
    rw [Nat.unpair_pair]
    show witVal Dom adj (Nat.pair k v).unpair.1 (Nat.pair k v).unpair.2 = _
    rw [Nat.unpair_pair]
    unfold witVal; rw [dif_pos h]
  rw [this, decodeSet_finset]

lemma mkA_counter (Dom : Set ℕ) (adj : ℕ → ℕ → Prop) (k v j : ℕ)
    (h : ∃ T : Finset ℕ, (∀ y ∈ T, y ∈ Dom) ∧ (decodeSet j).card < k * sampleP adj (decodeSet j) T) :
    decodeSet (mkA Dom adj (counterKey k v j)) = h.choose := by
  have : mkA Dom adj (counterKey k v j) = Encodable.encode h.choose.toList := by
    show mkA' Dom adj (Nat.pair 3 (Nat.pair k (Nat.pair v j))).unpair.1
      (Nat.pair 3 (Nat.pair k (Nat.pair v j))).unpair.2 = _
    rw [Nat.unpair_pair]
    show cntVal Dom adj (Nat.pair k (Nat.pair v j)).unpair.1
      (Nat.pair k (Nat.pair v j)).unpair.2.unpair.2 = _
    rw [Nat.unpair_pair, Nat.unpair_pair]
    unfold cntVal; rw [dif_pos h]
  rw [this, decodeSet_finset]

lemma sample_mkA (Dom : Set ℕ) (adj : ℕ → ℕ → Prop) (hs : ∀ x y, adj x y → adj y x)
    (A T : Finset ℕ) : sample (mkA Dom adj) A T = sampleP adj A T := by
  unfold sample sampleP
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [Finset.card_filter, Finset.card_filter]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  have e := mkA_edge Dom adj hs x y
  by_cases h1 : y ∉ A ∧ x ≠ y ∧ adj x y
  · rw [if_pos h1, if_pos ⟨h1.1, h1.2.1, e.2 h1.2.2⟩]
  · rw [if_neg h1, if_neg (fun h2 => h1 ⟨h2.1, h2.2.1, e.1 h2.2.2⟩)]

lemma testAt_mkA (Dom : Set ℕ) (adj : ℕ → ℕ → Prop) (hs : ∀ x y, adj x y → adj y x)
    (k v : ℕ) (A T : Finset ℕ) :
    testAt (mkA Dom adj) k v A T = true ↔ (A.Nonempty ∧ A.card ≤ v ∧ (∀ x ∈ A, x ∈ Dom) ∧
      ((∀ y ∈ T, y ∈ Dom) → k * sampleP adj A T ≤ A.card)) := by
  unfold testAt
  rw [decide_eq_true_iff, sample_mkA Dom adj hs]
  have e : ∀ B : Finset ℕ, (∀ x ∈ B, 0 < mkA Dom adj (domainKey x)) ↔ (∀ x ∈ B, x ∈ Dom) :=
    fun B => ⟨fun h x hx => (mkA_domain Dom adj x).1 (h x hx),
      fun h x hx => (mkA_domain Dom adj x).2 (h x hx)⟩
  rw [e A, e T]

lemma realizes_mkA (W : ℕ → ℕ → Bool) (Dom : Set ℕ) (adj : ℕ → ℕ → Prop)
    (hs : ∀ x y, adj x y → adj y x) (hW : ∀ k v, W k v = true ↔ cutN Dom adj k v) :
    Realizes (mkA Dom adj) W := by
  rw [realizes_iff]
  intro k v j t
  rw [run_cutTest]
  split_ifs with hk
  · have h := (hW k v).1 hk
    rw [mkA_witness Dom adj k v h, testAt_mkA Dom adj hs]
    obtain ⟨h1, h2, h3, h4⟩ := h.choose_spec
    exact ⟨h1, h2, h3, fun hT => h4 _ hT⟩
  · have h : ¬ cutN Dom adj k v := fun h => hk ((hW k v).2 h)
    rw [Bool.not_eq_true']
    by_cases hA : (decodeSet j).Nonempty ∧ (decodeSet j).card ≤ v ∧ ∀ x ∈ decodeSet j, x ∈ Dom
    · have hT : ∃ T : Finset ℕ, (∀ y ∈ T, y ∈ Dom) ∧
          (decodeSet j).card < k * sampleP adj (decodeSet j) T := by
        by_contra hT
        push Not at hT
        exact h ⟨decodeSet j, hA.1, hA.2.1, hA.2.2, hT⟩
      rw [mkA_counter Dom adj k v j hT]
      obtain ⟨hT1, hT2⟩ := hT.choose_spec
      rw [Bool.eq_false_iff]
      intro ht
      rw [testAt_mkA Dom adj hs] at ht
      have := ht.2.2.2 hT1
      omega
    · rw [Bool.eq_false_iff]
      intro ht
      rw [testAt_mkA Dom adj hs] at ht
      exact hA ⟨ht.1, ht.2.1, ht.2.2.1⟩

def cutA (a : ℕ → ℕ) (k v : ℕ) : Prop := ∃ A : Finset ℕ, ∀ T, testAt a k v A T = true

lemma realizes_cutA (a : ℕ → ℕ) (W : ℕ → ℕ → Bool) (h : Realizes a W) (k v : ℕ) :
    W k v = true ↔ cutA a k v := by
  rw [realizes_iff] at h
  constructor
  · intro hk
    refine ⟨decodeSet (a (witnessKey k v)), fun T => ?_⟩
    have := h k v 0 (Encodable.encode T.toList)
    rw [run_cutTest, if_pos hk, decodeSet_finset] at this
    exact this
  · intro ⟨A, hA⟩
    by_contra hk
    have := h k v (Encodable.encode A.toList) 0
    rw [run_cutTest, if_neg hk, decodeSet_finset, hA] at this
    exact absurd this (by decide)


section Transfer
variable {U V : Type*}

lemma observed_comap (G : SimpleGraph V) (e : U ↪ V) (A T : Finset U) :
    observed (G.comap e) A T = observed G (A.map e) (T.map e) := by
  classical
  unfold observed outside
  rw [Finset.sum_map]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [Finset.filter_map, Finset.card_map]
  congr 1
  apply Finset.filter_congr
  intro q _
  simp [SimpleGraph.comap_adj]

def RCut (G : SimpleGraph V) (D : Set V) (k v : ℕ) : Prop :=
  ∃ A : Finset V, A.Nonempty ∧ A.card ≤ v ∧ ↑A ⊆ D ∧
    ∀ T : Finset V, ↑T ⊆ D → k * observed G A T ≤ A.card

lemma hasCut_comap_iff (G : SimpleGraph V) (e : U ↪ V) (k v : ℕ) :
    HasCut (G.comap e) k v ↔ RCut G (Set.range e) k v := by
  classical
  constructor
  · rintro ⟨A, hA, hc, hT⟩
    refine ⟨A.map e, hA.map, by simpa using hc, by simp [Set.range_subset_iff] , fun T hT' => ?_⟩
    have : T = (T.preimage e e.injective.injOn).map e := by
      ext y; simp only [Finset.mem_map, Finset.mem_preimage]
      constructor
      · intro hy; obtain ⟨x, rfl⟩ := hT' hy; exact ⟨x, hy, rfl⟩
      · rintro ⟨x, hx, rfl⟩; exact hx
    rw [this, ← observed_comap, Finset.card_map]
    exact hT _
  · rintro ⟨A, hA, hc, hAD, hT⟩
    obtain ⟨B, rfl⟩ : ∃ B : Finset U, A = B.map e := by
      refine ⟨A.preimage e e.injective.injOn, ?_⟩
      ext y; simp only [Finset.mem_map, Finset.mem_preimage]
      constructor
      · intro hy; obtain ⟨x, rfl⟩ := hAD hy; exact ⟨x, hy, rfl⟩
      · rintro ⟨x, hx, rfl⟩; exact hx
    refine ⟨B, Finset.map_nonempty.1 hA, by simpa using hc, fun T => ?_⟩
    rw [observed_comap]
    have := hT (T.map e) (by simp [Set.range_subset_iff])
    simpa using this

lemma sampleP_eq (adj : ℕ → ℕ → Prop) (hs : ∀ x y, adj x y → adj y x) (A T : Finset ℕ) :
    sampleP adj A T = observed (SimpleGraph.fromRel adj) A T := by
  classical
  unfold sampleP observed outside
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [Finset.card_filter, Finset.card_filter]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  have e : (y ∉ A ∧ x ≠ y ∧ adj x y) ↔ (y ∉ A ∧ (SimpleGraph.fromRel adj).Adj x y) := by
    simp only [SimpleGraph.fromRel_adj]
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, Or.inl h3⟩
    · rintro ⟨h1, h2, h3 | h3⟩
      · exact ⟨h1, h2, h3⟩
      · exact ⟨h1, h2, hs _ _ h3⟩
  by_cases h : y ∉ A ∧ x ≠ y ∧ adj x y
  · rw [if_pos h, if_pos (e.1 h)]
  · rw [if_neg h, if_neg (fun h' => h (e.2 h'))]

lemma cutN_iff (Dom : Set ℕ) (adj : ℕ → ℕ → Prop) (hs : ∀ x y, adj x y → adj y x) (k v : ℕ) :
    cutN Dom adj k v ↔ RCut (SimpleGraph.fromRel adj) Dom k v := by
  unfold cutN RCut
  simp only [sampleP_eq adj hs]
  rfl

end Transfer

lemma countable_closure {V : Type*} (S0 : Set V) (h0 : S0.Countable) (step : Finset V → Set V)
    (hs : ∀ A, (step A).Countable) :
    ∃ S : Set V, S.Countable ∧ S0 ⊆ S ∧ ∀ A : Finset V, ↑A ⊆ S → step A ⊆ S := by
  let C : ℕ → Set V := fun n => Nat.rec S0 (fun _ Cn => Cn ∪ ⋃ A ∈ {A : Finset V | ↑A ⊆ Cn}, step A) n
  have hC0 : C 0 = S0 := rfl
  have hCs : ∀ n, C (n + 1) = C n ∪ ⋃ A ∈ {A : Finset V | ↑A ⊆ C n}, step A := fun n => rfl
  have hfin : ∀ D : Set V, D.Countable → {A : Finset V | ↑A ⊆ D}.Countable := by
    intro D hD
    apply Set.MapsTo.countable_of_injOn (f := fun A : Finset V => (A : Set V))
      (t := {t | Set.Finite t ∧ t ⊆ D})
    · intro A hA; exact ⟨A.finite_toSet, hA⟩
    · intro A _ B _ h; exact Finset.coe_injective h
    · exact Set.countable_ofPred_finite_subset hD
  have hcount : ∀ n, (C n).Countable := by
    intro n
    induction n with
    | zero => exact h0
    | succ n ih =>
      rw [hCs]
      exact ih.union ((hfin _ ih).biUnion (fun A _ => hs A))
  have hmono : Monotone C := by
    apply monotone_nat_of_le_succ
    intro n; rw [hCs]; exact Set.subset_union_left
  refine ⟨⋃ n, C n, Set.countable_iUnion hcount, fun x hx => Set.mem_iUnion.2 ⟨0, hx⟩, ?_⟩
  have key : ∀ A : Finset V, ↑A ⊆ ⋃ n, C n → ∃ n, ↑A ⊆ C n := by
    intro A
    classical
    induction A using Finset.induction_on with
    | empty => intro _; exact ⟨0, by simp⟩
    | insert a A _ ih =>
      intro h
      rw [Finset.coe_insert, Set.insert_subset_iff] at h
      obtain ⟨m, hm⟩ := Set.mem_iUnion.1 h.1
      obtain ⟨n, hn⟩ := ih h.2
      refine ⟨max m n, ?_⟩
      rw [Finset.coe_insert, Set.insert_subset_iff]
      exact ⟨hmono (le_max_left m n) hm, hn.trans (hmono (le_max_right m n))⟩
  intro A hA
  obtain ⟨n, hn⟩ := key A hA
  intro x hx
  refine Set.mem_iUnion.2 ⟨n + 1, ?_⟩
  rw [hCs]
  exact Or.inr (Set.mem_biUnion (x := A) hn hx)

lemma hasCut_iff_RCut_closed {V : Type*} (G : SimpleGraph V) :
    ∃ S : Set V, S.Countable ∧ ∀ k v, HasCut G k v ↔ RCut G S k v := by
  classical
  let wit : ℕ → ℕ → Finset V := fun k v => if h : HasCut G k v then h.choose else ∅
  let cnt : Finset V → ℕ → Finset V := fun A k =>
    if h : ∃ T, A.card < k * observed G A T then h.choose else ∅
  obtain ⟨S, hSc, hS0, hstep⟩ := countable_closure (⋃ p : ℕ × ℕ, ↑(wit p.1 p.2))
    (Set.countable_iUnion (t := fun p : ℕ × ℕ => (↑(wit p.1 p.2) : Set V))
      (fun p => (wit p.1 p.2).finite_toSet.countable))
    (fun A => ⋃ k : ℕ, ↑(cnt A k)) (fun A => Set.countable_iUnion (t := fun k : ℕ => (↑(cnt A k) : Set V))
      (fun k => (cnt A k).finite_toSet.countable))
  refine ⟨S, hSc, fun k v => ⟨fun h => ?_, fun h => ?_⟩⟩
  · have hw : wit k v = h.choose := dif_pos h
    obtain ⟨h1, h2, h3⟩ := h.choose_spec
    refine ⟨h.choose, h1, h2, ?_, fun T _ => h3 T⟩
    rw [← hw]
    intro x hx
    exact hS0 (Set.mem_iUnion.2 ⟨(k, v), hx⟩)
  · obtain ⟨A, h1, h2, h3, h4⟩ := h
    refine ⟨A, h1, h2, fun T => ?_⟩
    by_contra hT
    push Not at hT
    have hex : ∃ T, A.card < k * observed G A T := ⟨T, hT⟩
    have hcn : cnt A k = hex.choose := dif_pos hex
    have hsub : ↑(cnt A k) ⊆ S := fun x hx => hstep A h3 (Set.mem_iUnion.2 ⟨k, hx⟩)
    rw [hcn] at hsub
    have := h4 _ hsub
    have := hex.choose_spec
    omega

lemma graph_to_nat {V : Type*} (G : SimpleGraph V) :
    ∃ (Dom : Set ℕ) (adj : ℕ → ℕ → Prop), (∀ x y, adj x y → adj y x) ∧
      ∀ k v, HasCut G k v ↔ cutN Dom adj k v := by
  obtain ⟨S, hSc, hS⟩ := hasCut_iff_RCut_closed G
  have : Countable S := hSc.to_subtype
  obtain ⟨f, hf⟩ := Countable.exists_injective_nat S
  let e : S ↪ ℕ := ⟨f, hf⟩
  let adj : ℕ → ℕ → Prop := fun x y => ∃ p q : S, e p = x ∧ e q = y ∧ G.Adj p q
  have hs : ∀ x y, adj x y → adj y x := by
    rintro x y ⟨p, q, rfl, rfl, h⟩; exact ⟨q, p, rfl, rfl, h.symm⟩
  refine ⟨Set.range e, adj, hs, fun k v => ?_⟩
  rw [cutN_iff _ adj hs, hS, ← hasCut_comap_iff]
  have hg : (SimpleGraph.fromRel adj).comap e = G.comap (Function.Embedding.subtype (· ∈ S)) := by
    ext p q
    simp only [SimpleGraph.comap_adj, SimpleGraph.fromRel_adj, Function.Embedding.subtype_apply]
    constructor
    · rintro ⟨-, ⟨p', q', h1, h2, h3⟩ | ⟨p', q', h1, h2, h3⟩⟩
      · rw [hf h1, hf h2] at h3; exact h3
      · rw [hf h1, hf h2] at h3; exact h3.symm
    · intro h
      exact ⟨fun h' => h.ne (congrArg Subtype.val (hf h')), Or.inl ⟨p, q, rfl, rfl, h⟩⟩
  rw [hg, hasCut_comap_iff]
  have hr : Set.range (Function.Embedding.subtype (· ∈ S)) = S := by ext x; simp
  rw [hr]

noncomputable def bdist (D : Set ℕ) (adj : ℕ → ℕ → Prop) (p q : D) : ℝ := by
  classical exact if p = q then 0 else if adj p q then 1 else 2

lemma bdist_cases (D : Set ℕ) (adj : ℕ → ℕ → Prop) (p q : D) :
    (p = q ∧ bdist D adj p q = 0) ∨ (p ≠ q ∧ adj p q ∧ bdist D adj p q = 1) ∨
      (p ≠ q ∧ ¬ adj p q ∧ bdist D adj p q = 2) := by
  unfold bdist
  by_cases h : p = q
  · left; simp [h]
  · right
    by_cases h' : adj p q
    · left; simp [h, h']
    · right; simp [h, h']

lemma bdist_comm (D : Set ℕ) (adj : ℕ → ℕ → Prop) (hs : ∀ x y, adj x y → adj y x) (x y : D) :
    bdist D adj x y = bdist D adj y x := by
  unfold bdist
  by_cases h : x = y
  · subst h; rfl
  · have h' : ¬ y = x := Ne.symm h
    by_cases ha : adj x y
    · simp [h, h', ha, hs _ _ ha]
    · have : ¬ adj y x := fun h2 => ha (hs _ _ h2)
      simp [h, h', ha, this]

lemma bdist_tri (D : Set ℕ) (adj : ℕ → ℕ → Prop) (x y z : D) :
    bdist D adj x z ≤ bdist D adj x y + bdist D adj y z := by
  have nn : ∀ p q, 0 ≤ bdist D adj p q := by
    intro p q
    rcases bdist_cases D adj p q with ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> rw [h] <;> norm_num
  have le2 : ∀ p q, bdist D adj p q ≤ 2 := by
    intro p q
    rcases bdist_cases D adj p q with ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> rw [h] <;> norm_num
  have ge1 : ∀ p q, p ≠ q → 1 ≤ bdist D adj p q := by
    intro p q hpq
    rcases bdist_cases D adj p q with ⟨h', _⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩
    · exact absurd h' hpq
    · rw [h]
    · rw [h]; norm_num
  by_cases hxz : x = z
  · subst hxz
    have : bdist D adj x x = 0 := by unfold bdist; simp
    rw [this]; linarith [nn x y, nn y x]
  by_cases hxy : x = y
  · subst hxy
    have : bdist D adj x x = 0 := by unfold bdist; simp
    rw [this]; linarith
  by_cases hyz : y = z
  · subst hyz
    have : bdist D adj y y = 0 := by unfold bdist; simp
    rw [this]; linarith
  linarith [le2 x z, ge1 x y hxy, ge1 y z hyz]

lemma bdist_zero (D : Set ℕ) (adj : ℕ → ℕ → Prop) (x y : D) (h : bdist D adj x y = 0) :
    x = y := by
  rcases bdist_cases D adj x y with ⟨h1, _⟩ | ⟨_, _, h3⟩ | ⟨_, _, h3⟩
  · exact h1
  · rw [h3] at h; norm_num at h
  · rw [h3] at h; norm_num at h

noncomputable def bmet (D : Set ℕ) (adj : ℕ → ℕ → Prop) (hs : ∀ x y, adj x y → adj y x) :
    MetricSpace D where
  dist := bdist D adj
  dist_self x := by unfold bdist; simp
  dist_comm x y := bdist_comm D adj hs x y
  dist_triangle := bdist_tri D adj
  eq_of_dist_eq_zero := bdist_zero D adj _ _


open OMA.S_mo_429662.GrowthInterval.Cheeger.MetricGeometry in
lemma geometric_of_realizes (a : ℕ → ℕ) (W : ℕ → ℕ → Bool) (h : Realizes a W)
    (hne : W 0 1 = true) : Geometric W := by
  classical
  let Dom : Set ℕ := {x | 0 < a (domainKey x)}
  let adj : ℕ → ℕ → Prop := fun x y => 0 < a (edgeKey x y)
  have hek : ∀ x y, edgeKey x y = edgeKey y x := by
    intro x y; unfold edgeKey; rw [min_comm, max_comm]
  have hs : ∀ x y, adj x y → adj y x := by
    intro x y hxy; show 0 < a (edgeKey y x); rw [hek]; exact hxy
  have hsample : ∀ A T, sample a A T = sampleP adj A T := by
    intro A T
    unfold sample sampleP
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [Finset.card_filter, Finset.card_filter]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    split_ifs <;> first | rfl | (exfalso; simp_all [adj])
  have hcut : ∀ k v, cutA a k v ↔ cutN Dom adj k v := by
    intro k v
    unfold cutA cutN
    simp only [testAt, decide_eq_true_eq, hsample]
    constructor
    · rintro ⟨A, hA⟩
      obtain ⟨h1, h2, h3, -⟩ := hA ∅
      exact ⟨A, h1, h2, h3, fun T hT => (hA T).2.2.2 hT⟩
    · rintro ⟨A, h1, h2, h3, h4⟩
      exact ⟨A, fun T => ⟨h1, h2, h3, fun hT => h4 T hT⟩⟩
  letI : MetricSpace Dom := bmet Dom adj hs
  have hd : ∀ p q : Dom, dist p q = bdist Dom adj p q := fun _ _ => rfl
  obtain ⟨A0, hA0⟩ := ((realizes_cutA a W h 0 1).1 hne)
  have hA0' := hA0 ∅
  simp only [testAt, decide_eq_true_eq] at hA0'
  obtain ⟨⟨x0, hx0⟩, -, hdom, -⟩ := hA0'
  have ge1 : ∀ p q : Dom, p ≠ q → 1 ≤ dist p q := by
    intro p q hpq
    rw [hd]
    rcases bdist_cases Dom adj p q with ⟨h', _⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩
    · exact absurd h' hpq
    · rw [h]
    · rw [h]; norm_num
  have le2 : ∀ p q : Dom, dist p q ≤ 2 := by
    intro p q; rw [hd]
    rcases bdist_cases Dom adj p q with ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> rw [h] <;> norm_num
  refine ⟨Dom, inferInstance, ⟨⟨x0, hdom x0 hx0⟩⟩,
    DiscreteTopology.of_forall_le_dist one_pos (fun p q hpq => ge1 p q hpq), ?_, 1, one_pos, ?_⟩
  · refine ⟨2, by norm_num, fun x y => ⟨fun _ => y, rfl, fun u v => ⟨?_, ?_⟩, fun v => ⟨v, le2 _ _⟩⟩⟩
    · rw [dist_self]; linarith [dist_nonneg (x := u) (y := v)]
    · rw [dist_self]; linarith [le2 u v]
  · intro k v
    rw [realizes_cutA a W h, hcut, cutN_iff Dom adj hs]
    have hg : atScale Dom 1 = (SimpleGraph.fromRel adj).comap (Function.Embedding.subtype (· ∈ Dom)) := by
      ext p q
      simp only [atScale, SimpleGraph.comap_adj, SimpleGraph.fromRel_adj,
        Function.Embedding.subtype_apply, hd]
      constructor
      · rintro ⟨hpq, hle⟩
        refine ⟨fun h' => hpq (Subtype.ext h'), ?_⟩
        rcases bdist_cases Dom adj p q with ⟨h', _⟩ | ⟨_, h2, _⟩ | ⟨_, _, h3⟩
        · exact absurd h' hpq
        · exact Or.inl h2
        · rw [h3] at hle; norm_num at hle
      · rintro ⟨hpq, hadj⟩
        have hpq' : p ≠ q := fun h' => hpq (congrArg Subtype.val h')
        have hadj' : adj p q := hadj.elim id (hs _ _)
        refine ⟨hpq', ?_⟩
        rcases bdist_cases Dom adj p q with ⟨h', _⟩ | ⟨_, _, h2⟩ | ⟨_, h2, _⟩
        · exact absurd h' hpq'
        · rw [h2]
        · exact absurd hadj' h2
    rw [hg, hasCut_comap_iff]
    have hr : Set.range (Function.Embedding.subtype (· ∈ Dom)) = Dom := by ext x; simp
    rw [hr]

open OMA.S_mo_429662.GrowthInterval.Cheeger.MetricGeometry in
theorem cheeger_desc : CheegerDescription := by
  intro f useFolner
  constructor
  · rintro ⟨g, hge, V, inst, ⟨x⟩, -, -, r, -, hW⟩
    obtain ⟨Dom, adj, hs, hc⟩ := graph_to_nat (atScale V r)
    have hR := realizes_mkA (cuts useFolner g) Dom adj hs (fun k v => (hW k v).trans (hc k v))
    refine ⟨g, hge, ?_, mkA Dom adj, finitePass_of_realizes _ _ hR⟩
    rw [hW]
    exact ⟨{x}, Finset.singleton_nonempty x, by simp, fun T => by simp⟩
  · rintro ⟨g, hge, h01, b, hb⟩
    obtain ⟨a, ha⟩ := exists_realizes _ b hb
    exact ⟨g, hge, geometric_of_realizes a _ ha h01⟩
end Cheeger


section DehnGen
open OMA.S_mo_429662.GrowthInterval.Dehn

variable {α β : Type*}

def tv : List (FreeGroup α × FreeGroup α × Bool) → FreeGroup α
  | [] => 1
  | (u, r, b) :: l => u * (if b then r else r⁻¹) * u⁻¹ * tv l

def Fl (R : Set (FreeGroup α)) (x : FreeGroup α) (k : ℕ) : Prop :=
  ∃ l : List (FreeGroup α × FreeGroup α × Bool), (∀ c ∈ l, c.2.1 ∈ R) ∧ tv l = x ∧ l.length = k

lemma filling_iff_Fl (R : Set (FreeGroup α)) (x : FreeGroup α) (k : ℕ) :
    Filling R x k ↔ Fl R x k := by
  constructor
  · intro h
    induction h with
    | empty => exact ⟨[], by simp, rfl, rfl⟩
    | cons u r b hr _ ih =>
      obtain ⟨l, h1, h2, h3⟩ := ih
      refine ⟨(u, r, b) :: l, ?_, ?_, by simp [h3]⟩
      · intro c hc
        rcases List.mem_cons.1 hc with rfl | hc
        · exact hr
        · exact h1 c hc
      · simp only [tv, h2]
  · rintro ⟨l, h1, rfl, rfl⟩
    induction l with
    | nil => exact Filling.empty
    | cons c l ih =>
      obtain ⟨u, r, b⟩ := c
      exact Filling.cons u r b (h1 (u, r, b) (by simp)) (ih (fun c hc => h1 c (by simp [hc])))

lemma tv_append (l1 l2 : List (FreeGroup α × FreeGroup α × Bool)) :
    tv (l1 ++ l2) = tv l1 * tv l2 := by
  induction l1 with
  | nil => simp [tv]
  | cons c l ih => obtain ⟨u, r, b⟩ := c; simp only [List.cons_append, tv, ih]; group

def tinv (c : FreeGroup α × FreeGroup α × Bool) : FreeGroup α × FreeGroup α × Bool :=
  (c.1, c.2.1, !c.2.2)

lemma tv_inv (l : List (FreeGroup α × FreeGroup α × Bool)) :
    tv (l.reverse.map tinv) = (tv l)⁻¹ := by
  induction l with
  | nil => simp [tv]
  | cons c l ih =>
    obtain ⟨u, r, b⟩ := c
    simp only [List.reverse_cons, List.map_append, tv_append, ih, List.map_cons, List.map_nil,
      tv, tinv]
    cases b <;> simp <;> group

lemma tv_conj (g : FreeGroup α) (l : List (FreeGroup α × FreeGroup α × Bool)) :
    tv (l.map (fun c => (g * c.1, c.2))) = g * tv l * g⁻¹ := by
  induction l with
  | nil => simp [tv]
  | cons c l ih => obtain ⟨u, r, b⟩ := c; simp only [List.map_cons, tv, ih]; group

lemma tv_hom (φ : FreeGroup α →* FreeGroup β) (l : List (FreeGroup α × FreeGroup α × Bool)) :
    tv (l.map (fun c => (φ c.1, φ c.2.1, c.2.2))) = φ (tv l) := by
  induction l with
  | nil => simp [tv]
  | cons c l ih =>
    obtain ⟨u, r, b⟩ := c
    simp only [List.map_cons, tv, ih]
    cases b <;> simp

lemma Fl_map (R : Set (FreeGroup α)) (R' : Set (FreeGroup β)) (φ : FreeGroup α →* FreeGroup β)
    (x : FreeGroup α) (k : ℕ) (l : List (FreeGroup α × FreeGroup α × Bool))
    (h1 : ∀ c ∈ l, c.2.1 ∈ R) (h2 : tv l = x) (h3 : l.length = k)
    (hφ : ∀ c ∈ l, c.2.1 ∈ R → φ c.2.1 ∈ R') : Fl R' (φ x) k := by
  refine ⟨l.map (fun c => (φ c.1, φ c.2.1, c.2.2)), ?_, by rw [tv_hom, h2], by simp [h3]⟩
  intro c hc
  obtain ⟨c', hc', rfl⟩ := List.mem_map.1 hc
  exact hφ c' hc' (h1 c' hc')

lemma mem_ncl_iff (R : Set (FreeGroup α)) (x : FreeGroup α) :
    x ∈ Subgroup.normalClosure R ↔ ∃ k, Fl R x k := by
  constructor
  · intro hx
    let N : Subgroup (FreeGroup α) :=
      { carrier := {x | ∃ k, Fl R x k}
        mul_mem' := by
          rintro a b ⟨k, l, h1, rfl, -⟩ ⟨k', l', h1', rfl, -⟩
          refine ⟨_, l ++ l', fun c hc => ?_, tv_append l l', rfl⟩
          rcases List.mem_append.1 hc with hc | hc
          · exact h1 c hc
          · exact h1' c hc
        one_mem' := ⟨0, [], by simp, rfl, rfl⟩
        inv_mem' := by
          rintro a ⟨k, l, h1, rfl, -⟩
          refine ⟨_, l.reverse.map tinv, fun c hc => ?_, tv_inv l, rfl⟩
          obtain ⟨c', hc', rfl⟩ := List.mem_map.1 hc
          exact h1 c' (List.mem_reverse.1 hc') }
    have hN : N.Normal := ⟨by
      rintro a ⟨k, l, h1, rfl, -⟩ g
      exact ⟨_, l.map (fun c => (g * c.1, c.2)), fun c hc => by
        obtain ⟨c', hc', rfl⟩ := List.mem_map.1 hc
        exact h1 c' hc', tv_conj g l, rfl⟩⟩
    have hR : R ⊆ N := fun r hr => ⟨1, [(1, r, true)], by simpa using hr, by simp [tv], rfl⟩
    exact Subgroup.normalClosure_le_normal hR hx
  · rintro ⟨k, l, h1, rfl, -⟩
    induction l with
    | nil => exact Subgroup.one_mem _
    | cons c l ih =>
      obtain ⟨u, r, b⟩ := c
      simp only [tv]
      refine Subgroup.mul_mem _ ?_ (ih (fun c hc => h1 c (by simp [hc])))
      have hr : r ∈ Subgroup.normalClosure R := Subgroup.subset_normalClosure (h1 (u, r, b) (by simp))
      cases b
      · simpa using (Subgroup.normalClosure_normal (s := R)).conj_mem _ (Subgroup.inv_mem _ hr) u
      · simpa using (Subgroup.normalClosure_normal (s := R)).conj_mem _ hr u

lemma null_iff (R : Set (FreeGroup α)) (x : FreeGroup α) :
    PresentedGroup.mk R x = 1 ↔ ∃ k, Filling R x k := by
  rw [PresentedGroup.mk_eq_one_iff, mem_ncl_iff]
  simp only [filling_iff_Fl]

end DehnGen


section DehnTable
open OMA.S_mo_429662.GrowthInterval.Dehn OMA.S_mo_429662.GrowthInterval.Dehn.FiniteTable

def RS {α : Type*} (S : List (α × Bool) → Bool) : Set (FreeGroup α) :=
  {x | ∃ w, S w = true ∧ FreeGroup.mk w = x}

lemma filling_iff_cert {d : ℕ} (S : Word d → Bool) (x : FreeGroup (Fin d)) (k : ℕ) :
    Filling (RS S) x k ↔ ∃ cs : Certificate d, allowed S cs = true ∧ evaluate cs = x ∧ cs.length = k := by
  constructor
  · intro h
    induction h with
    | empty => exact ⟨[], rfl, rfl, rfl⟩
    | cons u r b hr _ ih =>
      obtain ⟨w, hw, rfl⟩ := hr
      obtain ⟨cs, h1, h2, h3⟩ := ih
      refine ⟨(u.toWord, w, b) :: cs, ?_, ?_, by simp [h3]⟩
      · simp only [allowed, List.all_cons, Bool.and_eq_true] at h1 ⊢
        exact ⟨hw, h1⟩
      · simp only [evaluate, FreeGroup.mk_toWord, h2]
  · rintro ⟨cs, h1, rfl, rfl⟩
    induction cs with
    | nil => exact Filling.empty
    | cons c cs ih =>
      obtain ⟨u, r, b⟩ := c
      simp only [allowed, List.all_cons, Bool.and_eq_true] at h1
      exact Filling.cons (FreeGroup.mk u) (FreeGroup.mk r) b ⟨r, h1.1, rfl⟩ (ih h1.2)

lemma mem_words {d : ℕ} : ∀ (n : ℕ) (w : Word d), w ∈ words d n ↔ w.length ≤ n
  | 0, w => by cases w <;> simp [words]
  | n + 1, w => by
    cases w with
    | nil => simp [words]
    | cons a w =>
      simp only [words, Finset.mem_insert, reduceCtorEq, false_or, Finset.mem_biUnion,
        Finset.mem_univ, true_and, Finset.mem_image, List.cons.injEq, List.length_cons]
      constructor
      · rintro ⟨a', w', hw', rfl, rfl⟩
        have := (mem_words n w').1 hw'; omega
      · intro h
        exact ⟨a, w, (mem_words n w).2 (by omega), rfl, rfl⟩

noncomputable def area {α : Type*} (R : Set (FreeGroup α)) (x : FreeGroup α) : ℕ := by
  classical exact if h : ∃ k, Filling R x k then Nat.find h else 0

lemma area_le_iff {α : Type*} (R : Set (FreeGroup α)) (x : FreeGroup α) (k : ℕ) :
    area R x ≤ k ↔ (PresentedGroup.mk R x = 1 → ∃ m ≤ k, Filling R x m) := by
  classical
  rw [null_iff]
  unfold area
  split_ifs with h
  · rw [Nat.find_le_iff]
    exact ⟨fun h' _ => h', fun h' => h' h⟩
  · exact ⟨fun _ h' => absurd h' h, fun _ => Nat.zero_le _⟩

lemma area_le_of_filling {α : Type*} (R : Set (FreeGroup α)) (x : FreeGroup α) (k : ℕ)
    (h : Filling R x k) : area R x ≤ k := by
  rw [area_le_iff]; intro _; exact ⟨k, le_rfl, h⟩

lemma filling_area {α : Type*} (R : Set (FreeGroup α)) (x : FreeGroup α)
    (h : PresentedGroup.mk R x = 1) : Filling R x (area R x) := by
  classical
  have h' := (null_iff R x).1 h
  unfold area
  rw [dif_pos h']
  exact Nat.find_spec h'

noncomputable def delta {d : ℕ} (S : Word d → Bool) (n : ℕ) : ℕ :=
  (words d n).sup fun w => area (RS S) (FreeGroup.mk w)

lemma delta_mono {d : ℕ} (S : Word d → Bool) : Monotone (delta S) := by
  intro m n h
  apply Finset.sup_mono
  intro w hw
  rw [mem_words] at hw ⊢; omega

lemma isDehn_delta {d : ℕ} (S : Word d → Bool) : IsDehnFunction (RS S) (delta S) := by
  intro n k
  unfold delta
  rw [Finset.sup_le_iff]
  simp only [mem_words, area_le_iff]

lemma dehn_unique {α : Type*} (R : Set (FreeGroup α)) (g h : ℕ → ℕ)
    (hg : IsDehnFunction R g) (hh : IsDehnFunction R h) : g = h := by
  funext n
  apply le_antisymm
  · rw [hg, ← hh]
  · rw [hh, ← hg]

lemma stageCost_stable {d : ℕ} (S : Word d → Bool) (w : Word d) :
    ∃ T, ∀ t ≥ T, stageCost S w t = area (RS S) (FreeGroup.mk w) := by
  classical
  have hmem : ∀ t c, c ∈ costs S w t → Filling (RS S) (FreeGroup.mk w) c := by
    intro t c hc
    simp only [costs, Finset.mem_biUnion, Finset.mem_range] at hc
    obtain ⟨j, -, hj⟩ := hc
    unfold testCode at hj
    split at hj
    · simp at hj
    · rename_i cs _
      split_ifs at hj with h
      · rw [Finset.mem_singleton] at hj
        rw [filling_iff_cert]
        exact ⟨cs, h.1, h.2, hj.symm⟩
      · simp at hj
  by_cases hn : PresentedGroup.mk (RS S) (FreeGroup.mk w) = 1
  · obtain ⟨cs, h1, h2, h3⟩ := (filling_iff_cert S _ _).1 (filling_area _ _ hn)
    refine ⟨Encodable.encode cs + 1, fun t ht => ?_⟩
    have hin : area (RS S) (FreeGroup.mk w) ∈ costs S w t := by
      simp only [costs, Finset.mem_biUnion, Finset.mem_range]
      refine ⟨Encodable.encode cs, by omega, ?_⟩
      simp only [testCode, Encodable.encodek]
      rw [if_pos ⟨h1, h2⟩, h3]
      exact Finset.mem_singleton_self _
    unfold stageCost
    rw [dif_pos ⟨_, hin⟩]
    apply le_antisymm (Finset.min'_le _ _ hin)
    apply Finset.le_min'
    intro c hc
    exact area_le_of_filling _ _ _ (hmem t c hc)
  · refine ⟨0, fun t _ => ?_⟩
    have he : ¬ (costs S w t).Nonempty := by
      rintro ⟨c, hc⟩
      exact hn ((null_iff _ _).2 ⟨c, hmem t c hc⟩)
    unfold stageCost
    rw [dif_neg he]
    unfold area
    rw [dif_neg (fun h => hn ((null_iff _ _).2 h))]

lemma table_stable {d : ℕ} (S : Word d → Bool) (n : ℕ) :
    ∃ T, ∀ t ≥ T, table S n t = delta S n := by
  choose T hT using stageCost_stable S
  refine ⟨(words d n).sup T, fun t ht => ?_⟩
  unfold table delta
  apply Finset.sup_congr rfl
  intro w hw
  exact hT w t (le_trans (Finset.le_sup hw) ht)

lemma matches_iff {d : ℕ} (S : Word d → Bool) (f : Rate) :
    Matches f (table S) ↔ ∃ g : Rate, IsDehnFunction (RS S) g ∧ Answer.Equivalent g f := by
  choose T hT using table_stable S
  constructor
  · rintro ⟨a, b, ha, hb, h⟩
    refine ⟨⟨delta S, delta_mono S⟩, isDehn_delta S, ⟨b, hb, fun n => ?_⟩, ⟨a, ha, fun n => ?_⟩⟩
    · obtain ⟨T0, hT0⟩ := h n
      have := (hT0 (max T0 (T n)) (le_max_left _ _)).2
      rw [hT n _ (le_max_right _ _)] at this
      exact this
    · obtain ⟨T0, hT0⟩ := h n
      have := (hT0 (max T0 (T (a * n + a))) (le_max_left _ _)).1
      rw [hT _ _ (le_max_right _ _)] at this
      exact this
  · rintro ⟨g, hg, ⟨c1, hc1, h1⟩, ⟨c2, hc2, h2⟩⟩
    have hgd : (g : ℕ → ℕ) = delta S := dehn_unique _ _ _ hg (isDehn_delta S)
    refine ⟨c2, c1, hc2, hc1, fun n => ⟨max (T n) (T (c2 * n + c2)), fun t ht => ⟨?_, ?_⟩⟩⟩
    · rw [hT _ _ (le_trans (le_max_right _ _) ht)]
      have := h2 n; rw [hgd] at this; exact this
    · rw [hT _ _ (le_trans (le_max_left _ _) ht)]
      have := h1 n; rw [hgd] at this; exact this

end DehnTable


section DehnClauses
open OMA.S_mo_429662.GrowthInterval.Dehn OMA.S_mo_429662.GrowthInterval.Dehn.FiniteTable

lemma RS_decide {α : Type*} [DecidableEq α] (R : Set (FreeGroup α)) [DecidablePred (· ∈ R)] :
    RS (fun w => decide (FreeGroup.mk w ∈ R)) = R := by
  ext x
  simp only [RS, decide_eq_true_eq, Set.mem_setOf_eq]
  constructor
  · rintro ⟨w, hw, rfl⟩; exact hw
  · intro hx; exact ⟨x.toWord, by rw [FreeGroup.mk_toWord]; exact hx, FreeGroup.mk_toWord⟩

lemma clause2 (f : Rate) :
    (∃ (d : ℕ) (R : Set (FreeGroup (Fin d))) (g : Rate), IsDehnFunction R g ∧ Answer.Equivalent g f) ↔
      ∃ (d : ℕ) (S : Word d → Bool), Matches f (table S) := by
  classical
  constructor
  · rintro ⟨d, R, g, hg, he⟩
    refine ⟨d, fun w => decide (FreeGroup.mk w ∈ R), ?_⟩
    rw [matches_iff, RS_decide]
    exact ⟨g, hg, he⟩
  · rintro ⟨d, S, h⟩
    obtain ⟨g, hg, he⟩ := (matches_iff S f).1 h
    exact ⟨d, RS S, g, hg, he⟩

lemma relators_eq (P : PresentationCode) : relators P = RS (fun w => decide (w ∈ P.2)) := by
  ext x; simp [relators, RS]

lemma clause3 (f : Rate) :
    (∃ (P : PresentationCode) (g : Rate), IsDehnFunction (relators P) g ∧ Answer.Equivalent g f) ↔
      ∃ e : ℕ, Matches f (numberTable e) := by
  constructor
  · rintro ⟨P, g, hg, he⟩
    refine ⟨Encodable.encode P, ?_⟩
    have hr : readPresentation (Encodable.encode P) = P := by
      simp [readPresentation, Encodable.encodek]
    show Matches f (table (fun w => decide (w ∈ (readPresentation (Encodable.encode P)).2)))
    rw [hr, matches_iff, ← relators_eq]
    exact ⟨g, hg, he⟩
  · rintro ⟨e, h⟩
    obtain ⟨g, hg, he⟩ := (matches_iff _ f).1 h
    exact ⟨readPresentation e, g, by rw [relators_eq]; exact hg, he⟩


lemma certified_iff {d : ℕ} (S : Word d → Bool) (g : FreeGroup (Fin d)) :
    Certified S g ↔ PresentedGroup.mk (RS S) g = 1 := by
  rw [null_iff]
  simp only [filling_iff_cert, Certified]
  constructor
  · rintro ⟨cs, h1, h2⟩; exact ⟨cs.length, cs, h1, h2, rfl⟩
  · rintro ⟨k, cs, h1, h2, -⟩; exact ⟨cs, h1, h2⟩

lemma fp_presented {m : ℕ} (s : Set (FreeGroup (Fin m))) (hs : s.Finite) :
    Group.IsFinitelyPresented (PresentedGroup s) := by
  refine ⟨m, PresentedGroup.mk s, PresentedGroup.mk_surjective s, ?_⟩
  have : (PresentedGroup.mk s).ker = Subgroup.normalClosure s := by
    ext x; rw [MonoidHom.mem_ker, PresentedGroup.mk_eq_one_iff]
  rw [this]
  exact ⟨s, hs, rfl⟩

lemma fp_iff_fqc {α : Type} (R : Set (FreeGroup α)) :
    Group.IsFinitelyPresented (PresentedGroup R) ↔
      FiniteQuotientCode (fun w : List (α × Bool) => PresentedGroup.mk R (FreeGroup.mk w) = 1) := by
  classical
  constructor
  · intro hfp
    obtain ⟨n, s, hs, ⟨iso⟩⟩ := Group.IsFinitelyPresented.exists_mulEquiv_presentedGroup
      (G := PresentedGroup R)
    let L : List (Word n) := hs.toFinset.toList.map FreeGroup.toWord
    have hL : RS (listOracle L) = s := by
      ext x
      simp only [RS, listOracle, decide_eq_true_eq, L, List.mem_map, Finset.mem_toList,
        Set.Finite.mem_toFinset, Set.mem_setOf_eq]
      constructor
      · rintro ⟨w, ⟨y, hy, rfl⟩, rfl⟩; rw [FreeGroup.mk_toWord]; exact hy
      · intro hx; exact ⟨x.toWord, ⟨x, hx, rfl⟩, FreeGroup.mk_toWord⟩
    let F : α → Word n := fun a =>
      (Function.surjInv (PresentedGroup.mk_surjective s) (iso (PresentedGroup.of a))).toWord
    have hF : ∀ x, PresentedGroup.mk s (substitution F x) = iso (PresentedGroup.mk R x) := by
      intro x
      have : (PresentedGroup.mk s).comp (substitution F) = iso.toMonoidHom.comp (PresentedGroup.mk R) := by
        apply FreeGroup.ext_hom
        intro a
        simp only [MonoidHom.comp_apply, substitution, FreeGroup.lift_apply_of, F,
          FreeGroup.mk_toWord, Function.surjInv_eq, MulEquiv.coe_toMonoidHom]
        rfl
      exact DFunLike.congr_fun this x
    refine ⟨n, L, F, fun w => ?_, fun z => ?_⟩
    · rw [certified_iff, hL, hF, MulEquiv.map_eq_one_iff]
    · obtain ⟨x', hx'⟩ := PresentedGroup.mk_surjective R (iso.symm (PresentedGroup.mk s (FreeGroup.mk z)))
      refine ⟨x'.toWord, ?_⟩
      rw [certified_iff, hL, map_mul, hF, FreeGroup.mk_toWord, hx', MulEquiv.apply_symm_apply,
        map_inv, mul_inv_cancel]
  · rintro ⟨m, L, F, h1, h2⟩
    let RL := RS (listOracle L)
    let ψ : FreeGroup α →* PresentedGroup RL := (PresentedGroup.mk RL).comp (substitution F)
    have hker : ψ.ker = Subgroup.normalClosure R := by
      ext x
      rw [MonoidHom.mem_ker, ← PresentedGroup.mk_eq_one_iff, ← FreeGroup.mk_toWord (x := x)]
      have := h1 x.toWord
      simp only at this
      rw [this, certified_iff]
      rfl
    have hsurj : Function.Surjective ψ := by
      intro y
      obtain ⟨z', rfl⟩ := PresentedGroup.mk_surjective RL y
      obtain ⟨w, hw⟩ := h2 z'.toWord
      rw [certified_iff, map_mul, map_inv, mul_inv_eq_one, FreeGroup.mk_toWord] at hw
      exact ⟨FreeGroup.mk w, hw⟩
    have hfin : RL.Finite := by
      apply (L.finite_toSet.image FreeGroup.mk).subset
      rintro x ⟨w, hw, rfl⟩
      simp only [listOracle, decide_eq_true_eq] at hw
      exact ⟨w, hw, rfl⟩
    have := fp_presented RL hfin
    let e1 : PresentedGroup R ≃* FreeGroup α ⧸ ψ.ker := QuotientGroup.quotientMulEquivOfEq hker.symm
    let e2 := QuotientGroup.quotientKerEquivOfSurjective ψ hsurj
    exact Group.IsFinitelyPresented.equiv (e1.trans e2).symm

lemma hasFiniteModel_iff {d : ℕ} (S : Word d → Bool) :
    HasFiniteModel S ↔ Group.IsFinitelyPresented (PresentedGroup (RS S)) := by
  rw [fp_iff_fqc]
  unfold HasFiniteModel
  have : (fun w : Word d => Certified S (FreeGroup.mk w)) =
      (fun w => PresentedGroup.mk (RS S) (FreeGroup.mk w) = 1) :=
    funext fun w => propext (certified_iff S _)
  rw [this]

lemma clause4 (f : Rate) :
    (∃ (d : ℕ) (R : Set (FreeGroup (Fin d))) (g : Rate),
      Group.IsFinitelyPresented (PresentedGroup R) ∧ IsDehnFunction R g ∧ Answer.Equivalent g f) ↔
      ∃ (d : ℕ) (S : Word d → Bool), HasFiniteModel S ∧ Matches f (table S) := by
  classical
  constructor
  · rintro ⟨d, R, g, hfp, hg, he⟩
    refine ⟨d, fun w => decide (FreeGroup.mk w ∈ R), ?_, ?_⟩
    · rw [hasFiniteModel_iff, RS_decide]; exact hfp
    · rw [matches_iff, RS_decide]; exact ⟨g, hg, he⟩
  · rintro ⟨d, S, hm, h⟩
    obtain ⟨g, hg, he⟩ := (matches_iff S f).1 h
    exact ⟨d, RS S, g, (hasFiniteModel_iff S).1 hm, hg, he⟩

open OMA.S_mo_429662.GrowthInterval.Dehn.CountableAlphabet in
lemma reports_iff (S : Words ℕ → Bool) (w : Words ℕ) (k : ℕ) :
    reports S w k ↔ Filling (RS S) (FreeGroup.mk w) k := by
  have key : ∀ x k, Filling (RS S) x k ↔ ∃ t : Trace, (t.all fun p => S p.2.1) = true ∧
      value t = x ∧ t.length = k := by
    intro x k
    constructor
    · intro h
      induction h with
      | empty => exact ⟨[], rfl, rfl, rfl⟩
      | cons u r b hr _ ih =>
        obtain ⟨w, hw, rfl⟩ := hr
        obtain ⟨cs, h1, h2, h3⟩ := ih
        refine ⟨(u.toWord, w, b) :: cs, ?_, ?_, by simp [h3]⟩
        · simp only [List.all_cons, Bool.and_eq_true] at h1 ⊢
          exact ⟨hw, h1⟩
        · simp only [value, FreeGroup.mk_toWord, h2]
    · rintro ⟨cs, h1, rfl, rfl⟩
      induction cs with
      | nil => exact Filling.empty
      | cons c cs ih =>
        obtain ⟨u, r, b⟩ := c
        simp only [List.all_cons, Bool.and_eq_true] at h1
        exact Filling.cons (FreeGroup.mk u) (FreeGroup.mk r) b ⟨r, h1.1, rfl⟩ (ih h1.2)
  rw [key]; rfl

open OMA.S_mo_429662.GrowthInterval.Dehn.CountableAlphabet in
lemma wordTest_iff (S : Words ℕ → Bool) (g : ℕ → ℕ) :
    WordTest S g ↔ IsDehnFunction (RS S) g := by
  simp only [WordTest, reports_iff, ← null_iff]
  constructor
  · rintro ⟨h1, h2⟩ n k
    constructor
    · intro hk w hw hn
      obtain ⟨j, hj, hf⟩ := h1 w n hw hn
      exact ⟨j, le_trans hj hk, hf⟩
    · intro h
      by_contra hk
      push Not at hk
      obtain ⟨w, hw, hn, hno⟩ := h2 n k hk
      obtain ⟨m, hm, hf⟩ := h w hw hn
      exact hno m hm hf
  · intro h
    refine ⟨fun w n hw hn => (h n (g n)).1 le_rfl w hw hn, fun n k hk => ?_⟩
    by_contra hno
    push Not at hno
    have := (h n k).2 (fun w hw hn => by
      by_contra hc
      push Not at hc
      obtain ⟨j, hj, hf⟩ := hno w hw hn
      exact absurd hf (by
        have := hc j hj
        exact this))
    omega

open OMA.S_mo_429662.GrowthInterval.Dehn.CountableAlphabet in
lemma finiteModel_iff (S : Words ℕ → Bool) :
    FiniteModel S ↔ Group.IsFinitelyPresented (PresentedGroup (RS S)) := by
  rw [fp_iff_fqc]
  unfold FiniteModel
  have : (fun w : Words ℕ => ∃ k, reports S w k) =
      (fun w => PresentedGroup.mk (RS S) (FreeGroup.mk w) = 1) :=
    funext fun w => propext (by simp only [reports_iff, null_iff])
  rw [this]
end DehnClauses


section DehnTransfer
open OMA.S_mo_429662.GrowthInterval.Dehn OMA.S_mo_429662.GrowthInterval.Dehn.FiniteTable

variable {α γ : Type}

def wset (w : List (α × Bool)) : Set α := {a | ∃ b, (a, b) ∈ w}

lemma wset_countable (w : List (α × Bool)) : (wset w).Countable := by
  apply (w.map Prod.fst).finite_toSet.countable.mono
  rintro a ⟨b, hb⟩
  exact List.mem_map.2 ⟨(a, b), hb, rfl⟩

noncomputable def tw (x : FreeGroup α) : List (α × Bool) := by
  classical exact x.toWord

lemma mk_tw (x : FreeGroup α) : FreeGroup.mk (tw x) = x := by
  classical
  unfold tw
  convert FreeGroup.mk_toWord (x := x)

def wl (x : FreeGroup α) : Set α := wset (tw x)

lemma lift_word (j : γ → α) : ∀ w : List (α × Bool), wset w ⊆ Set.range j →
    ∃ w' : List (γ × Bool), w'.map (fun x => (j x.1, x.2)) = w
  | [], _ => ⟨[], rfl⟩
  | p :: w, h => by
    obtain ⟨a, ha⟩ := h (show p.1 ∈ wset (p :: w) from ⟨p.2, by simp⟩)
    obtain ⟨w', hw'⟩ := lift_word j w (fun x ⟨b, hb⟩ => h ⟨b, List.mem_cons_of_mem _ hb⟩)
    exact ⟨(a, p.2) :: w', by simp [ha, hw']⟩

lemma inside (j : γ → α) (ρ : FreeGroup α →* FreeGroup γ) (hρ : ∀ x, ρ (FreeGroup.map j x) = x)
    (x : FreeGroup α) (hx : wl x ⊆ Set.range j) : FreeGroup.map j (ρ x) = x := by
  obtain ⟨w', hw'⟩ := lift_word j (tw x) hx
  have : x = FreeGroup.map j (FreeGroup.mk w') := by
    rw [FreeGroup.map.mk, hw', mk_tw]
  rw [this, hρ]

lemma push_filling (j : γ → α) (R : Set (FreeGroup α)) (x : FreeGroup γ) (k : ℕ)
    (h : Filling (FreeGroup.map j ⁻¹' R) x k) : Filling R (FreeGroup.map j x) k := by
  rw [filling_iff_Fl] at h ⊢
  obtain ⟨l, h1, h2, h3⟩ := h
  exact Fl_map _ _ (FreeGroup.map j) x k l h1 h2 h3 (fun c _ hc => hc)

/-- Closedness of a letter set with respect to minimal fillings. -/
def Closed1 (R : Set (FreeGroup α)) (B : Set α) : Prop :=
  ∀ W : List (α × Bool), wset W ⊆ B → PresentedGroup.mk R (FreeGroup.mk W) = 1 →
    ∃ l : List (FreeGroup α × FreeGroup α × Bool), (∀ c ∈ l, c.2.1 ∈ R) ∧
      tv l = FreeGroup.mk W ∧ l.length = area R (FreeGroup.mk W) ∧ ∀ c ∈ l, wl c.1 ⊆ B ∧ wl c.2.1 ⊆ B

lemma pull_min (j : γ → α) (ρ : FreeGroup α →* FreeGroup γ) (hρ : ∀ x, ρ (FreeGroup.map j x) = x)
    (R : Set (FreeGroup α)) (hC : Closed1 R (Set.range j)) (w : List (γ × Bool))
    (hn : PresentedGroup.mk R (FreeGroup.map j (FreeGroup.mk w)) = 1) :
    Filling (FreeGroup.map j ⁻¹' R) (FreeGroup.mk w) (area R (FreeGroup.map j (FreeGroup.mk w))) := by
  rw [FreeGroup.map.mk] at hn ⊢
  have hw : wset (w.map fun x => (j x.1, x.2)) ⊆ Set.range j := by
    rintro a ⟨b, hb⟩
    obtain ⟨p, _, hp⟩ := List.mem_map.1 hb
    exact ⟨p.1, congrArg Prod.fst hp⟩
  obtain ⟨l, h1, h2, h3, h4⟩ := hC _ hw hn
  rw [filling_iff_Fl]
  have := Fl_map R (FreeGroup.map j ⁻¹' R) ρ _ _ l h1 h2 h3 (fun c hc hr => by
    show FreeGroup.map j (ρ c.2.1) ∈ R
    rw [inside j ρ hρ _ (h4 c hc).2]; exact hr)
  rwa [← FreeGroup.map.mk, hρ] at this

lemma null_transfer (j : γ → α) (ρ : FreeGroup α →* FreeGroup γ) (hρ : ∀ x, ρ (FreeGroup.map j x) = x)
    (R : Set (FreeGroup α)) (hC : Closed1 R (Set.range j)) (w : List (γ × Bool)) :
    PresentedGroup.mk (FreeGroup.map j ⁻¹' R) (FreeGroup.mk w) = 1 ↔
      PresentedGroup.mk R (FreeGroup.map j (FreeGroup.mk w)) = 1 := by
  constructor
  · intro h
    obtain ⟨k, hk⟩ := (null_iff _ _).1 h
    exact (null_iff _ _).2 ⟨k, push_filling j R _ k hk⟩
  · intro h
    exact (null_iff _ _).2 ⟨_, pull_min j ρ hρ R hC w h⟩

def Closed2 (R : Set (FreeGroup α)) (g : ℕ → ℕ) (B : Set α) : Prop :=
  ∀ n k, k < g n → ∃ W : List (α × Bool), wset W ⊆ B ∧ W.length ≤ n ∧
    PresentedGroup.mk R (FreeGroup.mk W) = 1 ∧ ¬ ∃ m ≤ k, Filling R (FreeGroup.mk W) m

lemma dehn_transfer (j : γ → α) (ρ : FreeGroup α →* FreeGroup γ) (hρ : ∀ x, ρ (FreeGroup.map j x) = x)
    (R : Set (FreeGroup α)) (g : ℕ → ℕ) (hg : IsDehnFunction R g)
    (hC : Closed1 R (Set.range j)) (hC2 : Closed2 R g (Set.range j)) :
    IsDehnFunction (FreeGroup.map j ⁻¹' R) g := by
  intro n k
  constructor
  · intro hk w hw hn
    rw [null_transfer j ρ hρ R hC] at hn
    have hlen : (w.map fun x => (j x.1, x.2)).length ≤ n := by simpa using hw
    have hn' := hn
    rw [FreeGroup.map.mk] at hn'
    obtain ⟨m, hm, hf⟩ := (hg n k).1 hk _ hlen hn'
    rw [← FreeGroup.map.mk] at hf
    exact ⟨_, le_trans (area_le_of_filling _ _ _ hf) hm, pull_min j ρ hρ R hC w hn⟩
  · intro h
    by_contra hk
    push Not at hk
    obtain ⟨W, hW, hlen, hn, hno⟩ := hC2 n k hk
    obtain ⟨w, rfl⟩ := lift_word j W hW
    rw [← FreeGroup.map.mk] at hn hno
    have hn' := (null_transfer j ρ hρ R hC w).2 hn
    obtain ⟨m, hm, hf⟩ := h w (by simpa using hlen) hn'
    exact hno ⟨m, hm, push_filling j R _ m hf⟩

lemma exists_retract (j : γ → α) (hj : Function.Injective j) :
    ∃ ρ : FreeGroup α →* FreeGroup γ, ∀ x, ρ (FreeGroup.map j x) = x := by
  by_cases hne : Nonempty γ
  · refine ⟨FreeGroup.map (Function.invFun j), fun x => ?_⟩
    have : (FreeGroup.map (Function.invFun j)).comp (FreeGroup.map j) = MonoidHom.id _ := by
      apply FreeGroup.ext_hom
      intro a
      simp [Function.leftInverse_invFun hj a]
    exact DFunLike.congr_fun this x
  · rw [not_nonempty_iff] at hne
    refine ⟨1, fun x => ?_⟩
    have : (1 : FreeGroup α →* FreeGroup γ).comp (FreeGroup.map j) = MonoidHom.id _ := by
      apply FreeGroup.ext_hom
      intro a
      exact isEmptyElim a
    exact DFunLike.congr_fun this x


lemma exists_closed (R : Set (FreeGroup α)) (g : ℕ → ℕ) (hg : IsDehnFunction R g)
    (E : Set α) (hE : E.Countable) :
    ∃ B : Set α, B.Countable ∧ E ⊆ B ∧ Closed1 R B ∧ Closed2 R g B := by
  classical
  let ml : FreeGroup α → List (FreeGroup α × FreeGroup α × Bool) := fun x =>
    if h : ∃ l : List (FreeGroup α × FreeGroup α × Bool), (∀ c ∈ l, c.2.1 ∈ R) ∧ tv l = x ∧
      l.length = area R x then h.choose else []
  let mlets : FreeGroup α → Set α := fun x => ⋃ c ∈ {c | c ∈ ml x}, wl c.1 ∪ wl c.2.1
  have hml : ∀ x, (mlets x).Countable := fun x =>
    (ml x).finite_toSet.countable.biUnion (fun c _ => (wset_countable _).union (wset_countable _))
  let wit : ℕ → ℕ → Set α := fun n k =>
    if h : ∃ W : List (α × Bool), W.length ≤ n ∧ PresentedGroup.mk R (FreeGroup.mk W) = 1 ∧
      ¬ ∃ m ≤ k, Filling R (FreeGroup.mk W) m then wset h.choose else ∅
  have hwit : ∀ n k, (wit n k).Countable := by
    intro n k
    simp only [wit]
    split_ifs
    · exact wset_countable _
    · exact Set.countable_empty
  let step : Finset α → Set α := fun A =>
    ⋃ w' : List (A × Bool), mlets (FreeGroup.mk (w'.map fun x => (x.1.val, x.2)))
  obtain ⟨B, hBc, hB0, hBs⟩ := countable_closure (E ∪ ⋃ p : ℕ × ℕ, wit p.1 p.2)
    (hE.union (Set.countable_iUnion (fun p => hwit p.1 p.2))) step
    (fun A => Set.countable_iUnion (fun w' => hml _))
  refine ⟨B, hBc, fun x hx => hB0 (Or.inl hx), ?_, ?_⟩
  · intro W hW hn
    let A : Finset α := (W.map Prod.fst).toFinset
    have hA : ↑A ⊆ B := by
      intro a ha
      simp only [A, List.coe_toFinset, Set.mem_setOf_eq, List.mem_map] at ha
      obtain ⟨p, hp, rfl⟩ := ha
      exact hW ⟨p.2, hp⟩
    obtain ⟨w', hw'⟩ := lift_word (Subtype.val : A → α) W (by
      rintro a ⟨b, hb⟩
      refine ⟨⟨a, ?_⟩, rfl⟩
      simp only [A, List.mem_toFinset, List.mem_map]
      exact ⟨(a, b), hb, rfl⟩)
    have hsub : mlets (FreeGroup.mk W) ⊆ B := by
      intro x hx
      apply hBs A hA
      refine Set.mem_iUnion.2 ⟨w', ?_⟩
      rw [hw']; exact hx
    have hex : ∃ l : List (FreeGroup α × FreeGroup α × Bool), (∀ c ∈ l, c.2.1 ∈ R) ∧
        tv l = FreeGroup.mk W ∧ l.length = area R (FreeGroup.mk W) :=
      (filling_iff_Fl _ _ _).1 (filling_area R _ hn)
    have hmlW : ml (FreeGroup.mk W) = hex.choose := dif_pos hex
    obtain ⟨h1, h2, h3⟩ := hex.choose_spec
    refine ⟨hex.choose, h1, h2, h3, fun c hc => ⟨fun a ha => hsub ?_, fun a ha => hsub ?_⟩⟩
    · exact Set.mem_biUnion (x := c) (by show c ∈ ml _; rw [hmlW]; exact hc) (Or.inl ha)
    · exact Set.mem_biUnion (x := c) (by show c ∈ ml _; rw [hmlW]; exact hc) (Or.inr ha)
  · intro n k hk
    have hex : ∃ W : List (α × Bool), W.length ≤ n ∧ PresentedGroup.mk R (FreeGroup.mk W) = 1 ∧
        ¬ ∃ m ≤ k, Filling R (FreeGroup.mk W) m := by
      by_contra hno
      push Not at hno
      have := (hg n k).2 (fun W hW hn => by
        exact hno W hW hn)
      omega
    have hw : wit n k = wset hex.choose := dif_pos hex
    obtain ⟨h1, h2, h3⟩ := hex.choose_spec
    refine ⟨hex.choose, ?_, h1, h2, h3⟩
    rw [← hw]
    intro x hx
    exact hB0 (Or.inr (Set.mem_iUnion.2 ⟨(n, k), hx⟩))

lemma enum_countable (B : Set α) (hB : B.Countable) :
    (∃ (d : ℕ) (j : Fin d → α), Function.Injective j ∧ Set.range j = B) ∨
      (∃ j : ℕ → α, Function.Injective j ∧ Set.range j = B) := by
  by_cases hf : B.Finite
  · left
    have : Finite B := hf.to_subtype
    let e := Finite.equivFin B
    refine ⟨Nat.card B, fun i => (e.symm i).val, ?_, ?_⟩
    · intro a b h; exact e.symm.injective (Subtype.ext h)
    · ext x
      constructor
      · rintro ⟨i, rfl⟩; exact (e.symm i).2
      · intro hx; exact ⟨e ⟨x, hx⟩, by simp only [Equiv.symm_apply_apply]⟩
  · right
    have : Countable B := hB.to_subtype
    have : Infinite B := (Set.infinite_coe_iff).2 hf
    obtain ⟨hd⟩ := nonempty_denumerable B
    let e := Denumerable.eqv B
    refine ⟨fun i => (e.symm i).val, ?_, ?_⟩
    · intro a b h; exact e.symm.injective (Subtype.ext h)
    · ext x
      constructor
      · rintro ⟨i, rfl⟩; exact (e.symm i).2
      · intro hx; exact ⟨e ⟨x, hx⟩, by simp⟩

lemma inside_word (j : γ → α) (ρ : FreeGroup α →* FreeGroup γ) (hρ : ∀ x, ρ (FreeGroup.map j x) = x)
    (w : List (α × Bool)) (hw : wset w ⊆ Set.range j) :
    FreeGroup.map j (ρ (FreeGroup.mk w)) = FreeGroup.mk w := by
  obtain ⟨w', rfl⟩ := lift_word j w hw
  rw [← FreeGroup.map.mk, hρ]

lemma fqc_transfer (j : γ → α) (ρ : FreeGroup α →* FreeGroup γ) (hρ : ∀ x, ρ (FreeGroup.map j x) = x)
    (R : Set (FreeGroup α)) (hC : Closed1 R (Set.range j))
    (m : ℕ) (L : List (Word m)) (F : α → Word m)
    (h1 : ∀ w : List (α × Bool), PresentedGroup.mk R (FreeGroup.mk w) = 1 ↔
      Certified (listOracle L) (substitution F (FreeGroup.mk w)))
    (Ws : Fin m → List (α × Bool))
    (hWs : ∀ i, Certified (listOracle L)
      (substitution F (FreeGroup.mk (Ws i)) * (FreeGroup.mk [(i, true)])⁻¹))
    (hWB : ∀ i, wset (Ws i) ⊆ Set.range j) :
    FiniteQuotientCode (fun w : List (γ × Bool) =>
      PresentedGroup.mk (FreeGroup.map j ⁻¹' R) (FreeGroup.mk w) = 1) := by
  let RL := RS (listOracle L)
  have hsub : substitution (F ∘ j) = (substitution F).comp (FreeGroup.map j) := by
    apply FreeGroup.ext_hom
    intro a
    simp [substitution]
  have hsub' : ∀ x, substitution (F ∘ j) x = substitution F (FreeGroup.map j x) :=
    fun x => DFunLike.congr_fun hsub x
  let θ : FreeGroup (Fin m) →* FreeGroup γ := FreeGroup.lift (fun i => ρ (FreeGroup.mk (Ws i)))
  have hθ : (PresentedGroup.mk RL).comp ((substitution F).comp ((FreeGroup.map j).comp θ)) =
      PresentedGroup.mk RL := by
    apply FreeGroup.ext_hom
    intro i
    simp only [MonoidHom.comp_apply, θ, FreeGroup.lift_apply_of]
    rw [inside_word j ρ hρ _ (hWB i)]
    have := hWs i
    rw [certified_iff, map_mul, map_inv, mul_inv_eq_one] at this
    exact this
  refine ⟨m, L, F ∘ j, fun w => ?_, fun z => ?_⟩
  · show PresentedGroup.mk _ _ = 1 ↔ _
    rw [null_transfer j ρ hρ R hC, FreeGroup.map.mk, h1, hsub', FreeGroup.map.mk]
  · refine ⟨tw (θ (FreeGroup.mk z)), ?_⟩
    rw [certified_iff, map_mul, map_inv, mul_inv_eq_one, mk_tw, hsub']
    exact DFunLike.congr_fun hθ (FreeGroup.mk z)
end DehnTransfer


section DehnFinal
open OMA.S_mo_429662.GrowthInterval.Dehn OMA.S_mo_429662.GrowthInterval.Dehn.FiniteTable

open OMA.S_mo_429662.GrowthInterval.Dehn.CountableAlphabet in
lemma clause1 (f : Rate) :
    (∃ (α : Type) (R : Set (FreeGroup α)) (g : Rate), IsDehnFunction R g ∧ Answer.Equivalent g f) ↔
      (∃ (d : ℕ) (S : Word d → Bool), Matches f (table S)) ∨
        ∃ (S : Words ℕ → Bool) (g : Rate), WordTest S g ∧ Answer.Equivalent g f := by
  classical
  constructor
  · rintro ⟨α, R, g, hg, he⟩
    obtain ⟨B, hBc, -, hC1, hC2⟩ := exists_closed R g hg ∅ Set.countable_empty
    rcases enum_countable B hBc with ⟨d, j, hj, hr⟩ | ⟨j, hj, hr⟩
    · obtain ⟨ρ, hρ⟩ := exists_retract j hj
      rw [← hr] at hC1 hC2
      left
      exact (clause2 f).1 ⟨d, _, g, dehn_transfer j ρ hρ R g hg hC1 hC2, he⟩
    · obtain ⟨ρ, hρ⟩ := exists_retract j hj
      rw [← hr] at hC1 hC2
      right
      refine ⟨fun w => decide (FreeGroup.mk w ∈ FreeGroup.map j ⁻¹' R), g, ?_, he⟩
      rw [wordTest_iff, RS_decide]
      exact dehn_transfer j ρ hρ R g hg hC1 hC2
  · rintro (h | ⟨S, g, hw, he⟩)
    · obtain ⟨d, R, g, hg, he⟩ := (clause2 f).2 h
      exact ⟨Fin d, R, g, hg, he⟩
    · exact ⟨ℕ, RS S, g, (wordTest_iff S g).1 hw, he⟩

open OMA.S_mo_429662.GrowthInterval.Dehn.CountableAlphabet in
lemma clause5 (f : Rate) :
    (∃ (α : Type) (R : Set (FreeGroup α)) (g : Rate),
      Group.IsFinitelyPresented (PresentedGroup R) ∧ IsDehnFunction R g ∧ Answer.Equivalent g f) ↔
      (∃ (d : ℕ) (S : Word d → Bool), HasFiniteModel S ∧ Matches f (table S)) ∨
        ∃ (S : Words ℕ → Bool) (g : Rate),
          FiniteModel S ∧ WordTest S g ∧ Answer.Equivalent g f := by
  classical
  constructor
  · rintro ⟨α, R, g, hfp, hg, he⟩
    obtain ⟨m, L, F, h1, h2⟩ := (fp_iff_fqc R).1 hfp
    let Ws : Fin m → List (α × Bool) := fun i => (h2 [(i, true)]).choose
    have hWs : ∀ i, Certified (listOracle L)
        (substitution F (FreeGroup.mk (Ws i)) * (FreeGroup.mk [(i, true)])⁻¹) :=
      fun i => (h2 [(i, true)]).choose_spec
    obtain ⟨B, hBc, hEB, hC1, hC2⟩ := exists_closed R g hg (⋃ i, wset (Ws i))
      (Set.countable_iUnion (fun i => wset_countable _))
    have hWB : ∀ i, wset (Ws i) ⊆ B := fun i x hx => hEB (Set.mem_iUnion.2 ⟨i, hx⟩)
    rcases enum_countable B hBc with ⟨d, j, hj, hr⟩ | ⟨j, hj, hr⟩
    · obtain ⟨ρ, hρ⟩ := exists_retract j hj
      rw [← hr] at hC1 hC2 hWB
      left
      refine (clause4 f).1 ⟨d, _, g, ?_, dehn_transfer j ρ hρ R g hg hC1 hC2, he⟩
      exact (fp_iff_fqc _).2 (fqc_transfer j ρ hρ R hC1 m L F h1 Ws hWs hWB)
    · obtain ⟨ρ, hρ⟩ := exists_retract j hj
      rw [← hr] at hC1 hC2 hWB
      right
      refine ⟨fun w => decide (FreeGroup.mk w ∈ FreeGroup.map j ⁻¹' R), g, ?_, ?_, he⟩
      · rw [finiteModel_iff, RS_decide]
        exact (fp_iff_fqc _).2 (fqc_transfer j ρ hρ R hC1 m L F h1 Ws hWs hWB)
      · rw [wordTest_iff, RS_decide]
        exact dehn_transfer j ρ hρ R g hg hC1 hC2
  · rintro (h | ⟨S, g, hm, hw, he⟩)
    · obtain ⟨d, R, g, hfp, hg, he⟩ := (clause4 f).2 h
      exact ⟨Fin d, R, g, hfp, hg, he⟩
    · exact ⟨ℕ, RS S, g, (finiteModel_iff S).1 hm, (wordTest_iff S g).1 hw, he⟩

theorem dehn_desc : DehnDescription := fun f =>
  ⟨clause1 f, clause2 f, clause3 f, clause4 f, clause5 f⟩

end DehnFinal

end OMA.Aux

theorem OMA.solution : type_of% @OMA.S_mo_429662.main :=
  ⟨OMA.Aux.order_desc, OMA.Aux.chain_desc, OMA.Aux.dehn_desc, OMA.Aux.cheeger_desc,
    OMA.Aux.finite_desc⟩
