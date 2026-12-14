import OMAReductions.R_mo_356098_R1

/-!
# mo-356098.R1.H1: the nimbers below `2^(2^k)` form a field

Own proof (proverW7).  From the mex definition of `nimMul` we prove, by the
usual excluded-option arguments, that nim multiplication is commutative,
distributes over xor and is associative.  The key device is the characterisation
`M_char`: a value that is not an option of `a ⊗ b` and below which every value is a
generalised option (indices merely different from `a`, `b`) equals `a ⊗ b`.
Then, by induction on `k`, with `X = 2^(2^k)`:
  closure of `[0, X)`, `a ⊗ X = X * a` for `a < X`, `X ⊗ X = X + X/2`,
  and `t ⊗ t ⊕ t < X/2` for `t < X`.
Inverses come from injectivity of `z ↦ a ⊗ z` on the finite set `[0, X)`.
-/

namespace OMA.W7_mo_356098
open OMA.S_mo_356098

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/mo-356098.R1.lean (author @DevinWatson)
theorem mex_not_mem (S : Finset ℕ) : mex S ∉ S :=
  Nat.sInf_mem (Infinite.exists_notMem_finset S)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/mo-356098.R1.lean (author @DevinWatson)
theorem mem_of_lt_mex {S : Finset ℕ} {m : ℕ} (hm : m < mex S) : m ∈ S := by
  by_contra h
  exact absurd (Nat.sInf_le h) (not_le_of_gt hm)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/mo-356098.R1.lean (author @DevinWatson)
theorem mex_eq_iff {S : Finset ℕ} {m : ℕ} :
    mex S = m ↔ m ∉ S ∧ ∀ y < m, y ∈ S := by
  constructor
  · rintro rfl
    exact ⟨mex_not_mem S, fun _ hy => mem_of_lt_mex hy⟩
  · rintro ⟨hm, hlt⟩
    apply le_antisymm
    · exact Nat.sInf_le hm
    · by_contra h
      exact mex_not_mem S (hlt (mex S) (lt_of_not_ge h))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/mo-356098.R1.lean (author @DevinWatson)
theorem nimMulAux_eq_of_le :
    ∀ n f a b : ℕ, a + b = n → n ≤ f → nimMulAux f a b = nimMul a b := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro f a b hab hf
    unfold nimMul
    rw [hab]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have ha : a = 0 := by omega
      have hb : b = 0 := by omega
      subst ha; subst hb
      cases f with
      | zero => rfl
      | succ f' => simp [nimMulAux, mex]
    · obtain ⟨f', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : f ≠ 0)
      obtain ⟨n', hn'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      conv_lhs => rw [nimMulAux]
      conv_rhs => rw [hn', nimMulAux]
      congr 1
      ext z
      simp only [Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists]
      constructor <;> rintro ⟨x, y, ⟨hx, hy⟩, rfl⟩ <;> refine ⟨x, y, ⟨hx, hy⟩, ?_⟩ <;>
      · rw [ih (x + b) (by omega) f' x b rfl (by omega),
            ih (x + b) (by omega) n' x b rfl (by omega),
            ih (a + y) (by omega) f' a y rfl (by omega),
            ih (a + y) (by omega) n' a y rfl (by omega),
            ih (x + y) (by omega) f' x y rfl (by omega),
            ih (x + y) (by omega) n' x y rfl (by omega)]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/mo-356098.R1.lean (author @DevinWatson)
theorem nimMul_def (a b : ℕ) :
    nimMul a b = mex ((Finset.range a ×ˢ Finset.range b).image fun p =>
      nimMul p.1 b ^^^ nimMul a p.2 ^^^ nimMul p.1 p.2) := by
  rcases Nat.eq_zero_or_pos (a + b) with hab | hab
  · have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    subst ha; subst hb
    simp [nimMul, nimMulAux, mex]
  · obtain ⟨n', hn'⟩ := Nat.exists_eq_succ_of_ne_zero hab.ne'
    unfold nimMul
    rw [hn', nimMulAux]
    congr 1
    ext z
    simp only [Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists]
    constructor <;> rintro ⟨x, y, ⟨hx, hy⟩, rfl⟩ <;> refine ⟨x, y, ⟨hx, hy⟩, ?_⟩
    · rw [nimMulAux_eq_of_le (x + b) n' x b rfl (by omega),
          nimMulAux_eq_of_le (a + y) n' a y rfl (by omega),
          nimMulAux_eq_of_le (x + y) n' x y rfl (by omega)]
      rfl
    · rw [nimMulAux_eq_of_le (x + b) n' x b rfl (by omega),
          nimMulAux_eq_of_le (a + y) n' a y rfl (by omega),
          nimMulAux_eq_of_le (x + y) n' x y rfl (by omega)]
      rfl

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/mo-356098.R1.lean (author @DevinWatson)
theorem nimMul_zero (a : ℕ) : nimMul a 0 = 0 := by
  rw [nimMul_def]; simp [mex]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/mo-356098.R1.lean (author @DevinWatson)
theorem zero_nimMul (b : ℕ) : nimMul 0 b = 0 := by
  rw [nimMul_def]; simp [mex]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/mo-356098.R1.lean (author @DevinWatson)
theorem nimMul_one (a : ℕ) : nimMul a 1 = a := by
  induction a using Nat.strong_induction_on with
  | h a ih =>
    rw [nimMul_def, mex_eq_iff]
    simp only [Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists,
      Nat.lt_one_iff]
    constructor
    · rintro ⟨x, y, ⟨hx, rfl⟩, h⟩
      rw [nimMul_zero, nimMul_zero, ih x hx] at h
      simp at h; omega
    · intro y hy
      refine ⟨y, 0, ⟨hy, rfl⟩, ?_⟩
      rw [nimMul_zero, nimMul_zero, ih y hy]
      simp

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/mo-356098.R1.lean (author @DevinWatson)
theorem nimMul_comm : ∀ n a b : ℕ, a + b = n → nimMul a b = nimMul b a := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro a b hab
    rw [nimMul_def, nimMul_def]
    congr 1
    ext z
    simp only [Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists]
    constructor
    · rintro ⟨x, y, ⟨hx, hy⟩, rfl⟩
      refine ⟨y, x, ⟨hy, hx⟩, ?_⟩
      rw [ih (y + a) (by omega) y a rfl,
          ih (b + x) (by omega) b x rfl,
          ih (y + x) (by omega) y x rfl,
          Nat.xor_comm (nimMul x b) (nimMul a y)]
    · rintro ⟨x, y, ⟨hx, hy⟩, rfl⟩
      refine ⟨y, x, ⟨hy, hx⟩, ?_⟩
      rw [ih (y + b) (by omega) y b rfl,
          ih (a + x) (by omega) a x rfl,
          ih (y + x) (by omega) y x rfl,
          Nat.xor_comm (nimMul x a) (nimMul b y)]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/mo-356098.R1.lean (author @DevinWatson)
theorem nimMul_comm' (a b : ℕ) : nimMul a b = nimMul b a :=
  nimMul_comm (a + b) a b rfl

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/mo-356098.R1.lean (author @DevinWatson)
theorem one_nimMul (b : ℕ) : nimMul 1 b = b := by
  rw [nimMul_comm', nimMul_one]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/mo-356098.R1.lean (author @DevinWatson)
theorem nimMul_two_two : nimMul 2 2 = 3 := by
  rw [nimMul_def, mex_eq_iff]
  simp only [Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists]
  constructor
  · rintro ⟨x, y, ⟨hx, hy⟩, h⟩
    interval_cases x <;> interval_cases y <;>
      simp [zero_nimMul, nimMul_zero, one_nimMul, nimMul_one] at h
  · intro z hz
    interval_cases z
    · exact ⟨0, 0, ⟨by omega, by omega⟩, by simp [zero_nimMul, nimMul_zero]⟩
    · exact ⟨1, 1, ⟨by omega, by omega⟩, by simp [one_nimMul, nimMul_one]⟩
    · exact ⟨1, 0, ⟨by omega, by omega⟩, by simp [nimMul_zero, one_nimMul]⟩


/-! ## Xor bookkeeping -/

theorem xlc (a b c : ℕ) : a ^^^ (b ^^^ c) = b ^^^ (a ^^^ c) := by
  rw [← Nat.xor_assoc, Nat.xor_comm a b, Nat.xor_assoc]

theorem xcl (a b : ℕ) : a ^^^ (a ^^^ b) = b := by
  rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]

theorem xz {a b : ℕ} : a = b ↔ a ^^^ b = 0 := by
  constructor
  · rintro rfl; exact Nat.xor_self a
  · intro h
    have h2 := congrArg (· ^^^ b) h
    simp only [Nat.zero_xor, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] at h2
    exact h2

/-! ## The excluded-option characterisation of `nimMul` -/

theorem M_ne {a b a' b' : ℕ} (ha : a' < a) (hb : b' < b) :
    nimMul a b ≠ nimMul a' b ^^^ nimMul a b' ^^^ nimMul a' b' := by
  intro h
  have hm := mex_not_mem ((Finset.range a ×ˢ Finset.range b).image fun p =>
      nimMul p.1 b ^^^ nimMul a p.2 ^^^ nimMul p.1 p.2)
  rw [← nimMul_def] at hm
  apply hm
  rw [Finset.mem_image]
  exact ⟨(a', b'), by simp [ha, hb], h.symm⟩

theorem M_lt {a b w : ℕ} (hw : w < nimMul a b) :
    ∃ a' < a, ∃ b' < b, w = nimMul a' b ^^^ nimMul a b' ^^^ nimMul a' b' := by
  rw [nimMul_def] at hw
  have := mem_of_lt_mex hw
  simp only [Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists] at this
  obtain ⟨x, y, ⟨hx, hy⟩, h⟩ := this
  exact ⟨x, hx, y, hy, h.symm⟩

/-- Generalised options (indices only required to differ) never hit `a ⊗ b`. -/
theorem key {a b a' b' : ℕ} (ha : a' ≠ a) (hb : b' ≠ b) :
    nimMul a b ≠ nimMul a' b ^^^ nimMul a b' ^^^ nimMul a' b' := by
  intro h
  rw [xz] at h
  rcases Nat.lt_or_gt_of_ne ha with ha | ha <;> rcases Nat.lt_or_gt_of_ne hb with hb | hb
  · apply M_ne ha hb
    rw [xz, ← h]; try simp only [Nat.xor_assoc, Nat.xor_comm, xlc, xcl, Nat.xor_self, Nat.xor_zero, Nat.zero_xor]
  · apply M_ne ha hb
    rw [xz, ← h]; try simp only [Nat.xor_assoc, Nat.xor_comm, xlc, xcl, Nat.xor_self, Nat.xor_zero, Nat.zero_xor]
  · apply M_ne ha hb
    rw [xz, ← h]; try simp only [Nat.xor_assoc, Nat.xor_comm, xlc, xcl, Nat.xor_self, Nat.xor_zero, Nat.zero_xor]
  · apply M_ne ha hb
    rw [xz, ← h]; try simp only [Nat.xor_assoc, Nat.xor_comm, xlc, xcl, Nat.xor_self, Nat.xor_zero, Nat.zero_xor]

theorem M_char {a b v : ℕ}
    (hA : ∀ a' < a, ∀ b' < b, v ≠ nimMul a' b ^^^ nimMul a b' ^^^ nimMul a' b')
    (hB : ∀ w < v, ∃ a', a' ≠ a ∧ ∃ b', b' ≠ b ∧
      w = nimMul a' b ^^^ nimMul a b' ^^^ nimMul a' b') :
    nimMul a b = v := by
  rcases lt_trichotomy v (nimMul a b) with h | h | h
  · obtain ⟨a', ha, b', hb, e⟩ := M_lt h
    exact absurd e (hA a' ha b' hb)
  · exact h.symm
  · obtain ⟨a', ha, b', hb, e⟩ := hB _ h
    exact absurd e (key ha hb)

/-! ## Distributivity -/

theorem M_xor_aux : ∀ n a b c : ℕ, a + b + c = n →
    nimMul a (b ^^^ c) = nimMul a b ^^^ nimMul a c := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
  intro a b c habc
  have IH : ∀ a₁ b₁ c₁, a₁ + b₁ + c₁ < n →
      nimMul a₁ (b₁ ^^^ c₁) = nimMul a₁ b₁ ^^^ nimMul a₁ c₁ :=
    fun a₁ b₁ c₁ h => ih _ h a₁ b₁ c₁ rfl
  apply M_char
  · intro a' ha' e he h
    rcases Nat.lt_xor_cases he with h1 | h1
    · obtain ⟨b', rfl⟩ : ∃ b', e = b' ^^^ c := ⟨e ^^^ c, by simp only [Nat.xor_assoc, Nat.xor_comm, xlc, xcl, Nat.xor_self, Nat.xor_zero, Nat.zero_xor]⟩
      have hb' : b' < b := by simpa only [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] using h1
      rw [IH a' b c (by omega), IH a b' c (by omega), IH a' b' c (by omega)] at h
      apply M_ne ha' hb'
      rw [xz] at h ⊢; rw [← h]; simp only [Nat.xor_assoc, Nat.xor_comm, xlc, xcl, Nat.xor_self, Nat.xor_zero, Nat.zero_xor]
    · obtain ⟨c', rfl⟩ : ∃ c', e = b ^^^ c' := ⟨e ^^^ b, by simp only [Nat.xor_assoc, Nat.xor_comm, xlc, xcl, Nat.xor_self, Nat.xor_zero, Nat.zero_xor]⟩
      have hc' : c' < c := by
        simpa only [Nat.xor_assoc, Nat.xor_comm, xlc, xcl, Nat.xor_self, Nat.xor_zero,
          Nat.zero_xor] using h1
      rw [IH a' b c (by omega), IH a b c' (by omega), IH a' b c' (by omega)] at h
      apply M_ne ha' hc'
      rw [xz] at h ⊢; rw [← h]; simp only [Nat.xor_assoc, Nat.xor_comm, xlc, xcl, Nat.xor_self, Nat.xor_zero, Nat.zero_xor]
  · intro w hw
    rcases Nat.lt_xor_cases hw with h1 | h1
    · obtain ⟨a', ha', b', hb', e⟩ := M_lt h1
      refine ⟨a', ha'.ne, b' ^^^ c, ?_, ?_⟩
      · intro hc
        apply hb'.ne
        have h2 := congrArg (· ^^^ c) hc
        simpa only [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] using h2
      · rw [IH a' b c (by omega), IH a b' c (by omega), IH a' b' c (by omega)]
        rw [xz] at e ⊢; rw [← e]; simp only [Nat.xor_assoc, Nat.xor_comm, xlc, xcl, Nat.xor_self, Nat.xor_zero, Nat.zero_xor]
    · obtain ⟨a', ha', c', hc', e⟩ := M_lt h1
      refine ⟨a', ha'.ne, b ^^^ c', ?_, ?_⟩
      · intro hc
        apply hc'.ne
        have h2 := congrArg (b ^^^ ·) hc
        simpa only [xcl] using h2
      · rw [IH a' b c (by omega), IH a b c' (by omega), IH a' b c' (by omega)]
        rw [xz] at e ⊢; rw [← e]; simp only [Nat.xor_assoc, Nat.xor_comm, xlc, xcl, Nat.xor_self, Nat.xor_zero, Nat.zero_xor]

theorem M_xor (a b c : ℕ) : nimMul a (b ^^^ c) = nimMul a b ^^^ nimMul a c :=
  M_xor_aux _ a b c rfl

theorem M_xor' (a b c : ℕ) : nimMul (a ^^^ b) c = nimMul a c ^^^ nimMul b c := by
  rw [nimMul_comm', M_xor, nimMul_comm' c a, nimMul_comm' c b]

/-! ## Associativity -/

theorem M_assoc_aux : ∀ n a b c : ℕ, a + b + c = n →
    nimMul (nimMul a b) c = nimMul a (nimMul b c) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
  intro a b c habc
  have IH : ∀ a₁ b₁ c₁, a₁ + b₁ + c₁ < n →
      nimMul (nimMul a₁ b₁) c₁ = nimMul a₁ (nimMul b₁ c₁) :=
    fun a₁ b₁ c₁ h => ih _ h a₁ b₁ c₁ rfl
  apply M_char
  · intro X' hX' c' hc' h
    obtain ⟨a', ha', b', hb', rfl⟩ := M_lt hX'
    simp only [M_xor'] at h
    rw [IH a' b c (by omega), IH a b' c (by omega), IH a' b' c (by omega),
      IH a b c' (by omega), IH a' b c' (by omega), IH a b' c' (by omega),
      IH a' b' c' (by omega)] at h
    apply key ha'.ne (M_ne hb' hc').symm
    simp only [M_xor]
    rw [xz] at h ⊢; rw [← h]; simp only [Nat.xor_assoc, Nat.xor_comm, xlc, xcl, Nat.xor_self, Nat.xor_zero, Nat.zero_xor]
  · intro w hw
    obtain ⟨a', ha', y, hy, rfl⟩ := M_lt hw
    obtain ⟨b', hb', c', hc', rfl⟩ := M_lt hy
    refine ⟨nimMul a' b ^^^ nimMul a b' ^^^ nimMul a' b', (M_ne ha' hb').symm, c', hc'.ne, ?_⟩
    simp only [M_xor, M_xor']
    rw [IH a' b c (by omega), IH a b' c (by omega), IH a' b' c (by omega),
      IH a b c' (by omega), IH a' b c' (by omega), IH a b' c' (by omega),
      IH a' b' c' (by omega)]
    simp only [Nat.xor_assoc, Nat.xor_comm, xlc, xcl, Nat.xor_self, Nat.xor_zero, Nat.zero_xor]

theorem M_assoc (a b c : ℕ) : nimMul (nimMul a b) c = nimMul a (nimMul b c) :=
  M_assoc_aux _ a b c rfl

theorem M_mmc (a b c d : ℕ) :
    nimMul (nimMul a b) (nimMul c d) = nimMul (nimMul a c) (nimMul b d) := by
  rw [M_assoc, ← M_assoc b, nimMul_comm' b c, M_assoc c, ← M_assoc a]

theorem M_eq_zero {a b : ℕ} (h : nimMul a b = 0) : a = 0 ∨ b = 0 := by
  rcases Nat.eq_zero_or_pos a with ha | ha
  · exact Or.inl ha
  rcases Nat.eq_zero_or_pos b with hb | hb
  · exact Or.inr hb
  exact (M_ne ha hb (by simp [h, zero_nimMul, nimMul_zero])).elim

/-- On a finite set closed under `nimMul`, multiplication by a nonzero element is onto. -/
theorem M_surj {N s : ℕ} (hcl : ∀ a b, a < N → b < N → nimMul a b < N) (hs : s < N)
    (hs0 : s ≠ 0) : ∀ r < N, ∃ z < N, nimMul s z = r := by
  let f : Fin N → Fin N := fun z => ⟨nimMul s z, hcl _ _ hs z.2⟩
  have hf : Function.Injective f := by
    intro z₁ z₂ h
    have h' : nimMul s z₁ = nimMul s z₂ := congrArg Fin.val h
    have h0 : nimMul s (z₁.val ^^^ z₂.val) = 0 := by rw [M_xor, h', Nat.xor_self]
    rcases M_eq_zero h0 with h1 | h1
    · exact absurd h1 hs0
    · exact Fin.ext (xz.2 h1)
  have hsurj := Finite.surjective_of_injective hf
  intro r hr
  obtain ⟨z, hz⟩ := hsurj ⟨r, hr⟩
  exact ⟨z.val, z.2, congrArg Fin.val hz⟩

/-! ## Bits of `2^i * q` -/

theorem mul_xor_lt {q r i : ℕ} (hr : r < 2 ^ i) : 2 ^ i * q ^^^ r = 2 ^ i * q + r := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_xor, Nat.testBit_two_pow_mul_add _ hr, Nat.testBit_two_pow_mul]
  by_cases hj : j < i
  · have : ¬ (j ≥ i) := by omega
    simp [hj, this]
  · have hr' : r.testBit j = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hr (Nat.pow_le_pow_right (by norm_num) (by omega)))
    have : j ≥ i := by omega
    simp [hj, this, hr']

theorem mul_xor_mul {p q i : ℕ} : 2 ^ i * p ^^^ 2 ^ i * q = 2 ^ i * (p ^^^ q) := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [Nat.testBit_xor, Nat.testBit_two_pow_mul]
  cases decide (j ≥ i) <;> simp

theorem two_le_X (k : ℕ) : 2 ≤ 2 ^ 2 ^ k := by
  have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  calc 2 = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ 2 ^ k := Nat.pow_le_pow_right (by norm_num) h1

theorem X_succ (k : ℕ) : 2 ^ 2 ^ (k + 1) = 2 ^ 2 ^ k * 2 ^ 2 ^ k := by
  rw [pow_succ, pow_mul, sq]

theorem two_dvd_X (k : ℕ) : 2 ∣ 2 ^ 2 ^ k :=
  dvd_pow_self 2 (by positivity)

/-! ## The field `[0, 2^(2^k))` -/

/-- The facts carried along the induction on `k`, with `X = 2^(2^k)`. -/
structure Lvl (k : ℕ) : Prop where
  cl : ∀ a b, a < 2 ^ 2 ^ k → b < 2 ^ 2 ^ k → nimMul a b < 2 ^ 2 ^ k
  mX : ∀ a, a < 2 ^ 2 ^ k → nimMul a (2 ^ 2 ^ k) = 2 ^ 2 ^ k * a
  XX : nimMul (2 ^ 2 ^ k) (2 ^ 2 ^ k) = 2 ^ 2 ^ k * 1 + 2 ^ 2 ^ k / 2
  tr : ∀ t, t < 2 ^ 2 ^ k → nimMul t t ^^^ t < 2 ^ 2 ^ k / 2

theorem lvl0 : Lvl 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b ha hb
    norm_num at ha hb ⊢
    interval_cases a
    · simp [zero_nimMul]
    · simpa [one_nimMul] using hb
  · intro a ha
    norm_num at ha ⊢
    interval_cases a
    · simp [zero_nimMul]
    · simp [one_nimMul]
  · norm_num
    exact nimMul_two_two
  · intro t ht
    norm_num at ht ⊢
    interval_cases t
    · simp [zero_nimMul]
    · simp [one_nimMul]

section Step
variable {k : ℕ} (L : Lvl k)
include L

theorem half_lt : 2 ^ 2 ^ k / 2 < 2 ^ 2 ^ k := by
  have := two_le_X k; omega

theorem XX' : nimMul (2 ^ 2 ^ k) (2 ^ 2 ^ k) = 2 ^ 2 ^ k * 1 ^^^ 2 ^ 2 ^ k / 2 := by
  rw [L.XX, mul_xor_lt (half_lt L)]

theorem decomp {u : ℕ} (hu : u < 2 ^ 2 ^ k * 2 ^ 2 ^ k) :
    u / 2 ^ 2 ^ k < 2 ^ 2 ^ k ∧ u % 2 ^ 2 ^ k < 2 ^ 2 ^ k ∧
      u = nimMul (u / 2 ^ 2 ^ k) (2 ^ 2 ^ k) ^^^ u % 2 ^ 2 ^ k := by
  have hX : 0 < 2 ^ 2 ^ k := by positivity
  have h1 : u / 2 ^ 2 ^ k < 2 ^ 2 ^ k := Nat.div_lt_of_lt_mul hu
  have h2 : u % 2 ^ 2 ^ k < 2 ^ 2 ^ k := Nat.mod_lt _ hX
  refine ⟨h1, h2, ?_⟩
  rw [L.mX _ h1, mul_xor_lt h2, Nat.div_add_mod]

/-- The product of `aX ⊕ b` and `cX ⊕ d`. -/
theorem prod_formula (a b c d : ℕ) :
    nimMul (nimMul a (2 ^ 2 ^ k) ^^^ b) (nimMul c (2 ^ 2 ^ k) ^^^ d) =
      nimMul (nimMul a c ^^^ nimMul a d ^^^ nimMul b c) (2 ^ 2 ^ k) ^^^
        (nimMul (nimMul a c) (2 ^ 2 ^ k / 2) ^^^ nimMul b d) := by
  rw [M_xor', M_xor, M_xor, M_mmc, XX' L, M_xor, mul_one]
  rw [M_xor' (nimMul a c ^^^ nimMul a d), M_xor']
  have e1 : nimMul (nimMul a (2 ^ 2 ^ k)) d = nimMul (nimMul a d) (2 ^ 2 ^ k) := by
    rw [M_assoc, nimMul_comm' (2 ^ 2 ^ k) d, ← M_assoc]
  have e2 : nimMul b (nimMul c (2 ^ 2 ^ k)) = nimMul (nimMul b c) (2 ^ 2 ^ k) := by
    rw [← M_assoc]
  rw [e1, e2]
  simp only [Nat.xor_assoc, Nat.xor_comm, xlc, xcl, Nat.xor_self, Nat.xor_zero, Nat.zero_xor]

theorem lt_of_parts {p q : ℕ} (hp : p < 2 ^ 2 ^ k) (hq : q < 2 ^ 2 ^ k) :
    nimMul p (2 ^ 2 ^ k) ^^^ q < 2 ^ 2 ^ k * 2 ^ 2 ^ k ∧
      nimMul p (2 ^ 2 ^ k) ^^^ q = 2 ^ 2 ^ k * p + q := by
  rw [L.mX _ hp, mul_xor_lt hq]
  refine ⟨?_, rfl⟩
  have : 2 ^ 2 ^ k * p + 2 ^ 2 ^ k ≤ 2 ^ 2 ^ k * 2 ^ 2 ^ k := by
    rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hp
  omega

theorem cl_succ : ∀ u v, u < 2 ^ 2 ^ (k + 1) → v < 2 ^ 2 ^ (k + 1) →
    nimMul u v < 2 ^ 2 ^ (k + 1) := by
  intro u v hu hv
  rw [X_succ] at hu hv ⊢
  obtain ⟨ha, hb, hu'⟩ := decomp L hu
  obtain ⟨hc, hd, hv'⟩ := decomp L hv
  rw [hu', hv', prod_formula L]
  have hX := L.cl
  apply (lt_of_parts L _ _).1
  · exact Nat.xor_lt_two_pow (Nat.xor_lt_two_pow (hX _ _ ha hc) (hX _ _ ha hd)) (hX _ _ hb hc)
  · exact Nat.xor_lt_two_pow (hX _ _ (hX _ _ ha hc) (half_lt L)) (hX _ _ hb hd)

theorem mZ_succ : ∀ u, u < 2 ^ 2 ^ (k + 1) →
    nimMul u (2 ^ 2 ^ (k + 1)) = 2 ^ 2 ^ (k + 1) * u := by
  intro u
  induction u using Nat.strong_induction_on with
  | h u ih =>
  intro hu
  have hZ : 0 < 2 ^ 2 ^ (k + 1) := by positivity
  apply M_char
  · intro u' hu' z' hz' h
    rw [ih u' hu' (by omega), Nat.xor_assoc, ← M_xor'] at h
    have hr : nimMul (u ^^^ u') z' < 2 ^ 2 ^ (k + 1) :=
      cl_succ L _ _ (Nat.xor_lt_two_pow hu (by omega)) hz'
    rw [mul_xor_lt hr] at h
    have : 2 ^ 2 ^ (k + 1) * u' + 2 ^ 2 ^ (k + 1) ≤ 2 ^ 2 ^ (k + 1) * u := by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hu'
    omega
  · intro w hw
    have hq : w / 2 ^ 2 ^ (k + 1) < u := by
      exact Nat.div_lt_of_lt_mul hw
    have hr : w % 2 ^ 2 ^ (k + 1) < 2 ^ 2 ^ (k + 1) := Nat.mod_lt _ hZ
    have hs0 : u ^^^ w / 2 ^ 2 ^ (k + 1) ≠ 0 := by
      intro h0; have := xz.2 h0; omega
    obtain ⟨z, hz, hzr⟩ := M_surj (cl_succ L) (Nat.xor_lt_two_pow hu (by omega)) hs0 _ hr
    refine ⟨w / 2 ^ 2 ^ (k + 1), hq.ne, z, hz.ne, ?_⟩
    rw [ih _ hq (by omega), Nat.xor_assoc, ← M_xor', hzr, mul_xor_lt hr, Nat.div_add_mod]

theorem sq_surj : ∀ w < 2 ^ 2 ^ (k + 1), ∃ z < 2 ^ 2 ^ (k + 1), nimMul z z = w := by
  let N := 2 ^ 2 ^ (k + 1)
  let f : Fin N → Fin N := fun z => ⟨nimMul z z, cl_succ L _ _ z.2 z.2⟩
  have hf : Function.Injective f := by
    intro z₁ z₂ h
    have h' : nimMul z₁ z₁ = nimMul z₂ z₂ := congrArg Fin.val h
    have h0 : nimMul (z₁.val ^^^ z₂.val) (z₁.val ^^^ z₂.val) = 0 := by
      rw [M_xor', M_xor, M_xor, nimMul_comm' z₂.val z₁.val, h']; simp only [Nat.xor_assoc, Nat.xor_comm, xlc, xcl, Nat.xor_self, Nat.xor_zero, Nat.zero_xor]
    rcases M_eq_zero h0 with h1 | h1 <;> exact Fin.ext (xz.2 h1)
  have hsurj := Finite.surjective_of_injective hf
  intro w hw
  obtain ⟨z, hz⟩ := hsurj ⟨w, hw⟩
  exact ⟨z.val, z.2, congrArg Fin.val hz⟩

theorem tr_succ : ∀ t, t < 2 ^ 2 ^ (k + 1) → nimMul t t ^^^ t < 2 ^ 2 ^ (k + 1) / 2 := by
  intro t ht
  rw [X_succ] at ht ⊢
  obtain ⟨ha, hb, ht'⟩ := decomp L ht
  set a := t / 2 ^ 2 ^ k
  set b := t % 2 ^ 2 ^ k
  rw [ht', prod_formula L, nimMul_comm' b a]
  have hX := L.cl
  have e : nimMul (nimMul a a ^^^ nimMul a b ^^^ nimMul a b) (2 ^ 2 ^ k) ^^^
      (nimMul (nimMul a a) (2 ^ 2 ^ k / 2) ^^^ nimMul b b) ^^^
      (nimMul a (2 ^ 2 ^ k) ^^^ b) =
      nimMul (nimMul a a ^^^ a) (2 ^ 2 ^ k) ^^^
        (nimMul (nimMul a a) (2 ^ 2 ^ k / 2) ^^^ nimMul b b ^^^ b) := by
    rw [M_xor' (nimMul a a) a]; simp only [Nat.xor_assoc, Nat.xor_comm, xlc, xcl, Nat.xor_self, Nat.xor_zero, Nat.zero_xor]
  rw [e]
  have hp := L.tr a ha
  have hq : nimMul (nimMul a a) (2 ^ 2 ^ k / 2) ^^^ nimMul b b ^^^ b < 2 ^ 2 ^ k :=
    Nat.xor_lt_two_pow (Nat.xor_lt_two_pow (hX _ _ (hX _ _ ha ha) (half_lt L)) (hX _ _ hb hb)) hb
  rw [(lt_of_parts L (lt_trans hp (half_lt L)) hq).2]
  have h2 : 2 ^ 2 ^ k * 2 ^ 2 ^ k / 2 = 2 ^ 2 ^ k * (2 ^ 2 ^ k / 2) :=
    Nat.mul_div_assoc _ (two_dvd_X k)
  rw [h2]
  have : 2 ^ 2 ^ k * (nimMul a a ^^^ a) + 2 ^ 2 ^ k ≤ 2 ^ 2 ^ k * (2 ^ 2 ^ k / 2) := by
    rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hp
  omega

theorem trsurj : ∀ r < 2 ^ 2 ^ (k + 1) / 2, ∃ s < 2 ^ 2 ^ (k + 1) / 2,
    nimMul (2 * s) (2 * s) ^^^ 2 * s = r := by
  let N := 2 ^ 2 ^ (k + 1) / 2
  have h2N : 2 * N = 2 ^ 2 ^ (k + 1) := Nat.mul_div_cancel' (two_dvd_X (k + 1))
  let f : Fin N → Fin N := fun s =>
    ⟨nimMul (2 * s) (2 * s) ^^^ 2 * s, tr_succ L _ (by have := s.2; omega)⟩
  have hf : Function.Injective f := by
    intro s₁ s₂ h
    have h' : nimMul (2 * s₁.val) (2 * s₁.val) ^^^ 2 * s₁.val =
        nimMul (2 * s₂.val) (2 * s₂.val) ^^^ 2 * s₂.val := congrArg Fin.val h
    set t := 2 * s₁.val ^^^ 2 * s₂.val with ht
    have h0 : nimMul t t ^^^ t = 0 := by
      rw [ht, M_xor', M_xor, M_xor, nimMul_comm' (2 * s₂.val) (2 * s₁.val)]
      rw [xz] at h'; rw [← h']; simp only [Nat.xor_assoc, Nat.xor_comm, xlc, xcl, Nat.xor_self, Nat.xor_zero, Nat.zero_xor]
    have h1 : nimMul t (t ^^^ 1) = 0 := by rw [M_xor, nimMul_one]; exact h0
    have hte : Even t := by
      rw [ht, Nat.even_xor]; simp
    have ht0 : t = 0 := by
      rcases M_eq_zero h1 with h3 | h3
      · exact h3
      · have := xz.2 h3; rw [this] at hte; exact absurd hte (by decide)
    have := xz.2 ht0
    exact Fin.ext (by omega)
  have hsurj := Finite.surjective_of_injective hf
  intro r hr
  obtain ⟨s, hs⟩ := hsurj ⟨r, hr⟩
  exact ⟨s.val, s.2, congrArg Fin.val hs⟩

theorem XX_succ : nimMul (2 ^ 2 ^ (k + 1)) (2 ^ 2 ^ (k + 1)) =
    2 ^ 2 ^ (k + 1) * 1 + 2 ^ 2 ^ (k + 1) / 2 := by
  have hZ2 := two_le_X (k + 1)
  have h2N : 2 * (2 ^ 2 ^ (k + 1) / 2) = 2 ^ 2 ^ (k + 1) :=
    Nat.mul_div_cancel' (two_dvd_X (k + 1))
  apply M_char
  · intro z₁ hz₁ z₂ hz₂ h
    rw [mZ_succ L _ hz₁, nimMul_comm', mZ_succ L _ hz₂, mul_xor_mul,
      mul_xor_lt (cl_succ L _ _ hz₁ hz₂)] at h
    have hm := cl_succ L _ _ hz₁ hz₂
    set s := z₁ ^^^ z₂ with hs
    have hs1 : s = 1 := by
      rcases Nat.lt_or_ge s 2 with h3 | h3
      · interval_cases s
        · simp at h; omega
        · rfl
      · have : 2 ^ 2 ^ (k + 1) * 2 ≤ 2 ^ 2 ^ (k + 1) * s := Nat.mul_le_mul_left _ h3
        omega
    rw [hs1] at h
    have hm2 : nimMul z₁ z₂ = 2 ^ 2 ^ (k + 1) / 2 := by omega
    have hz : z₂ = z₁ ^^^ 1 := by rw [← hs1, hs]; simp only [Nat.xor_assoc, Nat.xor_comm, xlc, xcl, Nat.xor_self, Nat.xor_zero, Nat.zero_xor]
    rw [hz, M_xor, nimMul_one] at hm2
    have := tr_succ L z₁ hz₁
    omega
  · intro w hw
    rcases Nat.lt_or_ge w (2 ^ 2 ^ (k + 1)) with hw1 | hw1
    · obtain ⟨z, hz, hzw⟩ := sq_surj L w hw1
      refine ⟨z, hz.ne, z, hz.ne, ?_⟩
      rw [nimMul_comm' (2 ^ 2 ^ (k + 1)) z, hzw]; simp only [Nat.xor_assoc, Nat.xor_comm, xlc, xcl, Nat.xor_self, Nat.xor_zero, Nat.zero_xor]
    · obtain ⟨s, hs, hsr⟩ := trsurj L (w - 2 ^ 2 ^ (k + 1)) (by omega)
      have h1 : 2 * s < 2 ^ 2 ^ (k + 1) := by omega
      have h2 : 2 * s ^^^ 1 < 2 ^ 2 ^ (k + 1) := by
        rw [Nat.xor_one_of_even (by simp)]; omega
      refine ⟨2 * s, h1.ne, 2 * s ^^^ 1, h2.ne, ?_⟩
      rw [mZ_succ L _ h1, nimMul_comm' (2 ^ 2 ^ (k + 1)), mZ_succ L _ h2, M_xor, nimMul_one]
      have e : 2 ^ 2 ^ (k + 1) * (2 * s) ^^^ 2 ^ 2 ^ (k + 1) * (2 * s ^^^ 1) ^^^
          (nimMul (2 * s) (2 * s) ^^^ 2 * s) =
          2 ^ 2 ^ (k + 1) * 1 ^^^ (nimMul (2 * s) (2 * s) ^^^ 2 * s) := by
        rw [mul_xor_mul, xcl]
      rw [e, hsr, mul_xor_lt (by omega)]
      omega

theorem lvl_succ : Lvl (k + 1) :=
  ⟨cl_succ L, mZ_succ L, XX_succ L, tr_succ L⟩

end Step

theorem lvl : ∀ k, Lvl k
  | 0 => lvl0
  | k + 1 => lvl_succ (lvl k)

theorem solution_H1 : OMA.R_mo_356098_R1.H1 := by
  intro k
  refine ⟨(lvl k).cl, M_assoc, ?_⟩
  intro a ha0 haX
  exact M_surj (lvl k).cl haX (by omega) 1 (by have := two_le_X k; omega)

end OMA.W7_mo_356098

theorem OMA.solution : OMA.R_mo_356098_R1.H1 := OMA.W7_mo_356098.solution_H1
