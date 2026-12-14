import OMAReductions.R_Erdos142_erdos_142_variants_lower_R51_H2_R2_H2_R1

private lemma excludes_progression {B : Finset ℕ} {k a d : ℕ} (hk : 3 ≤ k)
    (hfree : (B : Set ℕ).IsAPOfLengthFree k) (hd : 0 < d)
    (hterms : ∀ i < k, a + i * d ∈ B) : False := by
  let f (i : ℕ) := a + i * d
  let T := (Finset.range k).image f
  have hf : Function.Injective f := fun i j hij =>
    Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel hij)
  have hcard : T.card = k := by simp [T, Finset.card_image_of_injective _ hf]
  have hsub : (T : Set ℕ) ⊆ B := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    exact hterms i (Finset.mem_range.mp hi)
  have hset : (T : Set ℕ) = {a + n • d | (n : ℕ) (_ : n < (k : ℕ∞))} := by
    ext x
    simp [T, f]
  have hsmall := hfree _ hsub ⟨a, d, by simp [hcard], hset⟩
  exact (show (1 : ℕ∞) < k by exact_mod_cast (show 1 < k by omega)).not_ge hsmall

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R51_H2_R2_H2_R1.H2 := by
  intro N k hk B hB hfree
  let shift (p : ℕ × ℕ) := (p.1 + p.2, p.1)
  let S := ((Finset.Icc 1 N).product B).image shift
  have hinj : Function.Injective shift := by
    rintro ⟨t,b⟩ ⟨u,c⟩ he
    change (t + b, t) = (u + c, u) at he
    simp only [Prod.mk.injEq] at he ⊢
    omega
  refine ⟨S, ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨⟨t,b⟩, htb, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨ht, hb⟩ := Finset.mem_product.mp htb
    have := Finset.mem_Icc.mp (hB hb)
    have := Finset.mem_Icc.mp ht
    apply Finset.mem_product.mpr
    change t + b ∈ Finset.Icc 1 (2*N) ∧ t ∈ Finset.Icc 1 (2*N)
    simp only [Finset.mem_Icc]
    omega
  · simp [S, Finset.card_image_of_injective _ hinj]
  · have offset {u v : ℕ} (h : (u,v) ∈ S) : ∃ b ∈ B, u = v + b := by
      obtain ⟨⟨t,b⟩, htb, he⟩ := Finset.mem_image.mp h
      change (t+b,t) = (u,v) at he
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
      exact ⟨b, (Finset.mem_product.mp htb).2, rfl⟩
    intro x y d hd arms
    let m := k / 2
    obtain ⟨a, _, ha⟩ := offset (arms m (by rfl)).2
    apply excludes_progression hk hfree hd (a := a)
    intro i hi
    by_cases him : i ≤ m
    · obtain ⟨b, hb, he⟩ := offset (arms (m-i) (by omega)).2
      have hsplit := congrArg (fun n : ℕ => n*d) (show m = (m-i)+i by omega)
      simp only [Nat.add_mul] at hsplit
      have : a + i*d = b := by omega
      rwa [this]
    · have hbound : i-m ≤ m := by dsimp [m] at *; omega
      obtain ⟨b, hb, he⟩ := offset (arms (i-m) hbound).1
      have hsplit := congrArg (fun n : ℕ => n*d) (show i = m+(i-m) by omega)
      simp only [Nat.add_mul] at hsplit
      have : a + i*d = b := by omega
      rwa [this]
