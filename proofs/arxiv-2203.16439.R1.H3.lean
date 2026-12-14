import OMAReductions.R_arxiv_2203_16439_R1
import Mathlib

/-!
Regular Hadamard matrices of orders 36, 100 and 196 from a Goethals-Seidel array.

For a finite commutative ring `R` with `u * u` elements take four `+-1` functions `fa fb fc fd`
on `R` with sums
`u, -u, -u, u` whose periodic autocorrelations add up to `0` at every nonzero shift.
The Goethals-Seidel array (circulant blocks, back-circulant blocks obtained by
`z -> -z`, and the second block column negated) is a Hadamard matrix of order
`4 u ^ 2 = (2 u) ^ 2` with constant row sum `2 u`. The orthogonality is proved
symbolically; only the autocorrelation table and the four sums are checked by
the kernel.
-/

namespace OMAW_GS

variable {R : Type} [CommRing R] [Fintype R] [DecidableEq R]

/-- Reflection of a function on `R`. -/
def tl (F : R → ℤ) (w : R) : ℤ := F (-w)

/-- Periodic cross-correlation. -/
def corr (F G : R → ℤ) (t : R) : ℤ := ∑ w, F w * G (w + t)

/-- A signed circulant block entry. -/
def bC (e : ℤ) (F : R → ℤ) (x z : R) : ℤ := e * F (z - x)

/-- A signed back-circulant block entry. -/
def bR (e : ℤ) (F : R → ℤ) (x z : R) : ℤ := e * F (x + z)

/-- A `+-1` function given by the bits of a natural number along an indexing map. -/
def sgn (idx : R → ℕ) (m : ℕ) (w : R) : ℤ := if Nat.testBit m (idx w) then -1 else 1

theorem sgn_pm (idx : R → ℕ) (m : ℕ) (w : R) : sgn idx m w = 1 ∨ sgn idx m w = -1 := by
  unfold sgn
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

theorem prodCC (e e' : ℤ) (F G : R → ℤ) (x y : R) :
    ∑ z, bC e F x z * bC e' G y z = e * e' * corr F G (x - y) := by
  unfold bC corr
  rw [Finset.mul_sum]
  exact Fintype.sum_equiv (Equiv.subRight x) _ _ (fun z => by
    show e * F (z - x) * (e' * G (z - y)) = e * e' * (F (z - x) * G (z - x + (x - y)))
    rw [show z - x + (x - y) = z - y by ring]
    ring)

theorem prodCR (e e' : ℤ) (F G : R → ℤ) (x y : R) :
    ∑ z, bC e F x z * bR e' G y z = e * e' * corr F G (x + y) := by
  unfold bC bR corr
  rw [Finset.mul_sum]
  exact Fintype.sum_equiv (Equiv.subRight x) _ _ (fun z => by
    show e * F (z - x) * (e' * G (y + z)) = e * e' * (F (z - x) * G (z - x + (x + y)))
    rw [show z - x + (x + y) = y + z by ring]
    ring)

theorem prodRC (e e' : ℤ) (F G : R → ℤ) (x y : R) :
    ∑ z, bR e F x z * bC e' G y z = e * e' * corr F G (-x - y) := by
  unfold bC bR corr
  rw [Finset.mul_sum]
  exact Fintype.sum_equiv (Equiv.addLeft x) _ _ (fun z => by
    show e * F (x + z) * (e' * G (z - y)) = e * e' * (F (x + z) * G (x + z + (-x - y)))
    rw [show x + z + (-x - y) = z - y by ring]
    ring)

theorem prodRR (e e' : ℤ) (F G : R → ℤ) (x y : R) :
    ∑ z, bR e F x z * bR e' G y z = e * e' * corr F G (y - x) := by
  unfold bR corr
  rw [Finset.mul_sum]
  exact Fintype.sum_equiv (Equiv.addLeft x) _ _ (fun z => by
    show e * F (x + z) * (e' * G (y + z)) = e * e' * (F (x + z) * G (x + z + (y - x)))
    rw [show x + z + (y - x) = y + z by ring]
    ring)

theorem corr_swap (F G : R → ℤ) (t : R) : corr F G t = corr G F (-t) := by
  unfold corr
  exact Fintype.sum_equiv (Equiv.addRight t) _ _ (fun w => by
    show F w * G (w + t) = G (w + t) * F (w + t + -t)
    rw [show w + t + -t = w by ring]
    ring)

theorem swap_neg (F G : R → ℤ) (x y : R) :
    corr G F (-x - y) = corr F G (x + y) := by
  rw [corr_swap G F, show -(-x - y) = x + y by ring]

theorem self_flip (F : R → ℤ) (x y : R) :
    corr F F (x - y) = corr F F (y - x) := by
  rw [corr_swap F F, show -(x - y) = y - x by ring]

theorem tl_swap (F G : R → ℤ) (t : R) : corr (tl F) G t = corr (tl G) F t := by
  unfold corr tl
  exact Fintype.sum_equiv ((Equiv.neg (R)).trans (Equiv.subRight t)) _ _ (fun w => by
    show F (-w) * G (w + t) = G (-(-w - t)) * F (-w - t + t)
    rw [show -(-w - t) = w + t by ring, show -w - t + t = -w by ring]
    ring)

theorem tl_swap' (F G : R → ℤ) (t : R) : corr F (tl G) t = corr G (tl F) t := by
  unfold corr tl
  exact Fintype.sum_equiv ((Equiv.neg (R)).trans (Equiv.subRight t)) _ _ (fun w => by
    show F w * G (-(w + t)) = G (-w - t) * F (-(-w - t + t))
    rw [show -(-w - t + t) = w by ring, show -(w + t) = -w - t by ring]
    ring)

theorem tl_tl (F G : R → ℤ) (t : R) : corr (tl F) (tl G) t = corr G F t := by
  unfold corr tl
  exact Fintype.sum_equiv ((Equiv.neg (R)).trans (Equiv.subRight t)) _ _ (fun w => by
    show F (-w) * G (-(w + t)) = G (-w - t) * F (-w - t + t)
    rw [show -(w + t) = -w - t by ring, show -w - t + t = -w by ring]
    ring)

theorem sumC (e : ℤ) (F : R → ℤ) (x : R) : ∑ z, bC e F x z = e * ∑ w, F w := by
  unfold bC
  rw [← Finset.mul_sum]
  congr 1
  exact Fintype.sum_equiv (Equiv.subRight x) _ _ (fun z => rfl)

theorem sumR (e : ℤ) (F : R → ℤ) (x : R) : ∑ z, bR e F x z = e * ∑ w, F w := by
  unfold bR
  rw [← Finset.mul_sum]
  congr 1
  exact Fintype.sum_equiv (Equiv.addLeft x) _ _ (fun z => rfl)

theorem sumTl (F : R → ℤ) : ∑ w, tl F w = ∑ w, F w :=
  Fintype.sum_equiv (Equiv.neg (R)) _ _ (fun w => rfl)

/-- Four copies of `R`. -/
abbrev GI (S : Type) : Type := S ⊕ (S ⊕ (S ⊕ S))

/-- The Goethals-Seidel array with the second block column negated. -/
def M (a b c d : R → ℤ) : GI R → GI R → ℤ
  | Sum.inl x, Sum.inl z => bC 1 a x z
  | Sum.inl x, Sum.inr (Sum.inl z) => bR (-1) (tl b) x z
  | Sum.inl x, Sum.inr (Sum.inr (Sum.inl z)) => bR 1 (tl c) x z
  | Sum.inl x, Sum.inr (Sum.inr (Sum.inr z)) => bR 1 (tl d) x z
  | Sum.inr (Sum.inl x), Sum.inl z => bR (-1) (tl b) x z
  | Sum.inr (Sum.inl x), Sum.inr (Sum.inl z) => bC (-1) a x z
  | Sum.inr (Sum.inl x), Sum.inr (Sum.inr (Sum.inl z)) => bR 1 d x z
  | Sum.inr (Sum.inl x), Sum.inr (Sum.inr (Sum.inr z)) => bR (-1) c x z
  | Sum.inr (Sum.inr (Sum.inl x)), Sum.inl z => bR (-1) (tl c) x z
  | Sum.inr (Sum.inr (Sum.inl x)), Sum.inr (Sum.inl z) => bR 1 d x z
  | Sum.inr (Sum.inr (Sum.inl x)), Sum.inr (Sum.inr (Sum.inl z)) => bC 1 a x z
  | Sum.inr (Sum.inr (Sum.inl x)), Sum.inr (Sum.inr (Sum.inr z)) => bR 1 b x z
  | Sum.inr (Sum.inr (Sum.inr x)), Sum.inl z => bR (-1) (tl d) x z
  | Sum.inr (Sum.inr (Sum.inr x)), Sum.inr (Sum.inl z) => bR (-1) c x z
  | Sum.inr (Sum.inr (Sum.inr x)), Sum.inr (Sum.inr (Sum.inl z)) => bR (-1) b x z
  | Sum.inr (Sum.inr (Sum.inr x)), Sum.inr (Sum.inr (Sum.inr z)) => bC 1 a x z

theorem gs_regular (u : ℕ) (hn : Fintype.card R = u * u) (fa fb fc fd : R → ℤ)
    (ha : ∀ w, fa w = 1 ∨ fa w = -1) (hb : ∀ w, fb w = 1 ∨ fb w = -1)
    (hc : ∀ w, fc w = 1 ∨ fc w = -1) (hd : ∀ w, fd w = 1 ∨ fd w = -1)
    (sa : ∑ w, fa w = (u : ℤ)) (sb : ∑ w, fb w = -(u : ℤ))
    (sc : ∑ w, fc w = -(u : ℤ)) (sd : ∑ w, fd w = (u : ℤ))
    (hpaf : ∀ t : R, corr fa fa t + corr fb fb t + corr fc fc t + corr fd fd t =
      if t = 0 then 4 * ((u : ℤ) * u) else 0) :
    ∃ H : Matrix (Fin ((2 * u) ^ 2)) (Fin ((2 * u) ^ 2)) ℤ,
      OMA.S_arxiv_2203_16439.IsHadamardMatrix H ∧
        H.mulVec (fun _ => 1) = ((2 * u : ℕ) : ℤ) • (fun _ => 1) := by
  have hcard : Fintype.card (Fin ((2 * u) ^ 2)) = Fintype.card (GI R) := by
    simp only [GI, Fintype.card_fin, Fintype.card_sum]
    rw [hn]
    ring
  have hr2 : ((2 * u : ℕ) : ℤ) ^ 2 = 4 * ((u : ℤ) * u) := by
    push_cast
    ring
  have key : ∀ (x y : R) (i j : GI R), (i = j ↔ x = y) → ∀ S : ℤ,
      S = corr fa fa (y - x) + corr fb fb (y - x) + corr fc fc (y - x) + corr fd fd (y - x) →
      S = if i = j then ((2 * u : ℕ) : ℤ) ^ 2 else 0 := by
    intro x y i j hij S hS
    rw [hS, hpaf (y - x), hr2]
    by_cases h : x = y
    · rw [if_pos (sub_eq_zero.mpr h.symm), if_pos (hij.mpr h)]
    · rw [if_neg (fun h' => h (sub_eq_zero.mp h').symm), if_neg (fun h' => h (hij.mp h'))]
  have key0 : ∀ (i j : GI R), i ≠ j → ∀ S : ℤ, S = 0 →
      S = if i = j then ((2 * u : ℕ) : ℤ) ^ 2 else 0 := by
    intro i j hij S hS
    rw [hS, if_neg hij]
  refine OMA.R_arxiv_2203_16439_R1.regular_of_rows (Fintype.equivOfCardEq hcard)
    (M fa fb fc fd) ?_ ?_ ?_
  · intro i j
    rcases i with x | x | x | x <;> rcases j with z | z | z | z <;>
      simp only [M, bC, bR, tl] <;>
      first
      | exact OMA.R_arxiv_2203_16439_R1.signs_mul (by norm_num) (ha _)
      | exact OMA.R_arxiv_2203_16439_R1.signs_mul (by norm_num) (hb _)
      | exact OMA.R_arxiv_2203_16439_R1.signs_mul (by norm_num) (hc _)
      | exact OMA.R_arxiv_2203_16439_R1.signs_mul (by norm_num) (hd _)
  · intro i j
    rcases i with x | x | x | x <;> rcases j with y | y | y | y <;>
      simp only [Fintype.sum_sum_type, M, prodCC, prodCR, prodRC, prodRR]
    · exact key x y _ _ (by simp) _ (by rw [self_flip fa x y]; simp only [tl_tl]; ring)
    · first
      | exact key0 _ _ (by simp) _ (by rw [swap_neg fa (tl fb) x y, tl_swap fc fd (y - x)]; ring)
      | (rw [swap_neg fa (tl fb) x y, tl_swap fc fd (y - x)]; ring)
    · first
      | exact key0 _ _ (by simp) _ (by rw [swap_neg fa (tl fc) x y, tl_swap fb fd (y - x)]; ring)
      | (rw [swap_neg fa (tl fc) x y, tl_swap fb fd (y - x)]; ring)
    · first
      | exact key0 _ _ (by simp) _ (by rw [swap_neg fa (tl fd) x y, tl_swap fb fc (y - x)]; ring)
      | (rw [swap_neg fa (tl fd) x y, tl_swap fb fc (y - x)]; ring)
    · first
      | exact key0 _ _ (by simp) _ (by rw [swap_neg fa (tl fb) x y, tl_swap' fd fc (y - x)]; ring)
      | (rw [swap_neg fa (tl fb) x y, tl_swap' fd fc (y - x)]; ring)
    · exact key x y _ _ (by simp) _ (by rw [self_flip fa x y]; simp only [tl_tl]; ring)
    · first
      | exact key0 _ _ (by simp) _ (by rw [swap_neg fa fd x y, tl_tl fb fc (y - x)]; ring)
      | (rw [swap_neg fa fd x y, tl_tl fb fc (y - x)]; ring)
    · first
      | exact key0 _ _ (by simp) _ (by rw [swap_neg fa fc x y, tl_tl fb fd (y - x)]; ring)
      | (rw [swap_neg fa fc x y, tl_tl fb fd (y - x)]; ring)
    · first
      | exact key0 _ _ (by simp) _ (by rw [swap_neg fa (tl fc) x y, tl_swap' fd fb (y - x)]; ring)
      | (rw [swap_neg fa (tl fc) x y, tl_swap' fd fb (y - x)]; ring)
    · first
      | exact key0 _ _ (by simp) _ (by rw [swap_neg fa fd x y, tl_tl fc fb (y - x)]; ring)
      | (rw [swap_neg fa fd x y, tl_tl fc fb (y - x)]; ring)
    · exact key x y _ _ (by simp) _ (by rw [self_flip fa x y]; simp only [tl_tl]; ring)
    · first
      | exact key0 _ _ (by simp) _ (by rw [swap_neg fa fb x y, tl_tl fc fd (y - x)]; ring)
      | (rw [swap_neg fa fb x y, tl_tl fc fd (y - x)]; ring)
    · first
      | exact key0 _ _ (by simp) _ (by rw [swap_neg fa (tl fd) x y, tl_swap' fc fb (y - x)]; ring)
      | (rw [swap_neg fa (tl fd) x y, tl_swap' fc fb (y - x)]; ring)
    · first
      | exact key0 _ _ (by simp) _ (by rw [swap_neg fa fc x y, tl_tl fd fb (y - x)]; ring)
      | (rw [swap_neg fa fc x y, tl_tl fd fb (y - x)]; ring)
    · first
      | exact key0 _ _ (by simp) _ (by rw [swap_neg fa fb x y, tl_tl fd fc (y - x)]; ring)
      | (rw [swap_neg fa fb x y, tl_tl fd fc (y - x)]; ring)
    · exact key x y _ _ (by simp) _ (by rw [self_flip fa x y]; simp only [tl_tl]; ring)
  · intro i
    rcases i with x | x | x | x <;>
      simp only [Fintype.sum_sum_type, M, sumC, sumR, sumTl, sa, sb, sc, sd] <;>
      (simp only [Nat.cast_mul, Nat.cast_ofNat]; ring)

end OMAW_GS

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_arxiv_2203_16439_R1.H3 := by
  intro m hm
  rcases hm with rfl | rfl | rfl
  · exact OMAW_GS.gs_regular (R := ZMod 9) 3 (by norm_num [ZMod.card])
      (OMAW_GS.sgn (fun w => w.val) 131) (OMAW_GS.sgn (fun w => w.val) 222)
      (OMAW_GS.sgn (fun w => w.val) 243) (OMAW_GS.sgn (fun w => w.val) 336)
      (OMAW_GS.sgn_pm _ _) (OMAW_GS.sgn_pm _ _) (OMAW_GS.sgn_pm _ _) (OMAW_GS.sgn_pm _ _)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
  · exact OMAW_GS.gs_regular (R := ZMod 25) 5 (by norm_num [ZMod.card])
      (OMAW_GS.sgn (fun w => w.val) 6869856) (OMAW_GS.sgn (fun w => w.val) 28132767)
      (OMAW_GS.sgn (fun w => w.val) 9415149) (OMAW_GS.sgn (fun w => w.val) 3387654)
      (OMAW_GS.sgn_pm _ _) (OMAW_GS.sgn_pm _ _) (OMAW_GS.sgn_pm _ _) (OMAW_GS.sgn_pm _ _)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
  · exact OMAW_GS.gs_regular (R := ZMod 7 × ZMod 7) 7
      (by norm_num [Fintype.card_prod, ZMod.card])
      (OMAW_GS.sgn (fun w => 7 * w.1.val + w.2.val) 234042312512128)
      (OMAW_GS.sgn (fun w => 7 * w.1.val + w.2.val) 139352477479191)
      (OMAW_GS.sgn (fun w => 7 * w.1.val + w.2.val) 494038974566271)
      (OMAW_GS.sgn (fun w => 7 * w.1.val + w.2.val) 224834468632704)
      (OMAW_GS.sgn_pm _ _) (OMAW_GS.sgn_pm _ _) (OMAW_GS.sgn_pm _ _) (OMAW_GS.sgn_pm _ _)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
