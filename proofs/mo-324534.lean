import OMAStatements.S_mo_324534
import Mathlib

open OMA.S_mo_324534

def ff324534 (r : ℕ) : ℤ := if r = 0 then 1 else if r = 1 then -1 else 0

theorem block324534 (d : ℕ) (hd : 2 ≤ d) (i : ℕ) :
    ∑ s ∈ Finset.range d, ff324534 ((i + s) % d) = 0 := by
  induction i with
  | zero =>
    obtain ⟨e, rfl⟩ : ∃ e, d = e + 2 := ⟨d - 2, by omega⟩
    have hmod : ∀ s ∈ Finset.range (e + 2), ff324534 ((0 + s) % (e + 2)) = ff324534 s := by
      intro s hs
      rw [zero_add, Nat.mod_eq_of_lt (Finset.mem_range.mp hs)]
    rw [Finset.sum_congr rfl hmod, Finset.sum_range_succ', Finset.sum_range_succ']
    have hz : ∑ s ∈ Finset.range e, ff324534 (s + 1 + 1) = 0 :=
      Finset.sum_eq_zero (fun s _ => by simp [ff324534])
    rw [hz]
    simp [ff324534]
  | succ i ih =>
    have h1 := Finset.sum_range_succ' (fun s => ff324534 ((i + s) % d)) d
    have h2 := Finset.sum_range_succ (fun s => ff324534 ((i + s) % d)) d
    have hdd : (i + d) % d = (i + 0) % d := by simp
    rw [h2, hdd] at h1
    have : ∑ s ∈ Finset.range d, ff324534 ((i + 1 + s) % d) =
        ∑ s ∈ Finset.range d, ff324534 ((i + (s + 1)) % d) := by
      refine Finset.sum_congr rfl (fun s _ => ?_)
      congr 2
      ring
    rw [this]
    linarith

theorem period324534 (d : ℕ) (hd : 2 ≤ d) (i q : ℕ) :
    ∑ t ∈ Finset.range (d * q), ff324534 ((i + t) % d) = 0 := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih, zero_add]
    have : ∀ s ∈ Finset.range d, ff324534 ((i + (d * q + s)) % d) = ff324534 ((i + s) % d) := by
      intro s _
      congr 1
      rw [show i + (d * q + s) = (i + s) + d * q by ring, Nat.add_mul_mod_self_left]
    rw [Finset.sum_congr rfl this]
    exact block324534 d hd i

theorem OMA.solution : type_of% @OMA.S_mo_324534.main := by
  intro n w hw hwn hg
  set d := Nat.gcd n w with hdd
  have hd2 : 2 ≤ d := hg
  have hdn : d ∣ n := Nat.gcd_dvd_left n w
  have hdw : d ∣ w := Nat.gcd_dvd_right n w
  have hn0 : 0 < n := by omega
  rw [← Matrix.exists_mulVec_eq_zero_iff]
  refine ⟨fun j => ff324534 (j.val % d), ?_, ?_⟩
  · intro h
    have := congrFun h ⟨0, hn0⟩
    simp [ff324534] at this
  · funext i
    simp only [Matrix.mulVec, dotProduct, cyclicBand, Matrix.of_apply, Pi.zero_apply]
    have hsum : ∑ j : Fin n, (if ∃ t < w, (i.val + t) % n = j.val then (1 : ℤ) else 0) *
        ff324534 (j.val % d) =
        ∑ t ∈ Finset.range w, ff324534 ((i.val + t) % d) := by
      let g : ℕ → Fin n := fun t => ⟨(i.val + t) % n, Nat.mod_lt _ hn0⟩
      have hinj : Set.InjOn g ↑(Finset.range w) := by
        intro a ha b hb hab
        simp only [Finset.coe_range, Set.mem_Iio] at ha hb
        have h' : (i.val + a) % n = (i.val + b) % n := congrArg Fin.val hab
        have hm : a % n = b % n := Nat.ModEq.add_left_cancel' i.val h'
        rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hm
      have himg : (Finset.univ.filter fun j : Fin n => ∃ t < w, (i.val + t) % n = j.val) =
          (Finset.range w).image g := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_range, g]
        constructor
        · rintro ⟨t, ht, htj⟩
          exact ⟨t, ht, Fin.ext htj⟩
        · rintro ⟨t, ht, rfl⟩
          exact ⟨t, ht, rfl⟩
      simp only [ite_mul, one_mul, zero_mul]
      rw [← Finset.sum_filter, himg, Finset.sum_image hinj]
      refine Finset.sum_congr rfl (fun t _ => ?_)
      simp only [g]
      rw [Nat.mod_mod_of_dvd _ hdn]
    rw [hsum]
    obtain ⟨q, hq⟩ := hdw
    rw [hq]
    exact period324534 d hd2 i.val q
