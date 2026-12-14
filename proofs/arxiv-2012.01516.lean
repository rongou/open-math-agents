import OMAStatements.S_arxiv_2012_01516

open OMA.S_arxiv_2012_01516

theorem OMA.solution : type_of% @OMA.S_arxiv_2012_01516.main := by
  have tl : ∀ {b : Bool}, true ≤ b → b = true := by decide
  have h1 : ∀ (n : ℕ) (i : Fin (n + 1)) (f : (Fin (n + 1) → Bool) → Bool), Monotone f →
      col i (truthSet f ∩ floor i) ⊆ col i (truthSet f ∩ ceiling i) := by
    rintro n i f hf _ ⟨y, ⟨hy, -⟩, rfl⟩
    have hle : y ≤ Function.update y i true := fun j => by by_cases h : j = i <;> simp [h]
    exact ⟨Function.update y i true, ⟨tl ((show f y = true from hy).symm.le.trans (hf hle)), by simp [ceiling]⟩,
      funext fun j => by simp [Fin.removeNth, Fin.succAbove_ne]⟩
  refine ⟨h1, fun _ _ _ _ _ _ h =>
      ⟨Set.image_mono (Set.inter_subset_inter_left _ h),
       Set.image_mono (Set.inter_subset_inter_left _ h)⟩,
    fun n i f _ hf _ h => (h1 n i f hf).trans (Set.image_mono (Set.inter_subset_inter_left _ h)),
    fun n f g hf hg hfg x y h => ?_, fun n h hh => ?_⟩
  · have hi : Fin.init x ≤ Fin.init y := fun k => h k.castSucc
    cases hx : x (Fin.last n) <;> cases hy : y (Fin.last n) <;> simp [eta, hx, hy]
    · exact hf hi
    · cases hfx : f (Fin.init x)
      · simp
      · exact (hfg hfx) ▸ hg hi
    · have hl := h (Fin.last n); simp [hx, hy] at hl; cases tl hl
    · exact hg hi
  · have hm (b : Bool) : Monotone fun x : Fin n → Bool => h (Fin.snoc x b) :=
      fun x y hxy => hh fun j => Fin.lastCases (by simp) (fun k => by simpa using hxy k) j
    refine ⟨(fun x => h (Fin.snoc x false), fun x => h (Fin.snoc x true)),
      ⟨hm false, hm true,
       fun x (hx : h (Fin.snoc x false) = true) => tl (hx ▸ hh fun j =>
         Fin.lastCases (by simp) (fun _ => by simp) j),
       funext fun y => by
         cases hy : y (Fin.last n) <;> simp [eta, hy] <;> rw [← hy, Fin.snoc_init_self]⟩, ?_⟩
    rintro ⟨f, g⟩ ⟨-, -, -, rfl⟩
    ext x <;> simp [eta]
