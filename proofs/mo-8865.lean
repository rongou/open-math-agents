import OMAStatements.S_mo_8865
import Mathlib
open OMA.S_mo_8865
theorem OMA.solution : type_of% @OMA.S_mo_8865.main := by
  intro R _ I E M N _ _ _ _ _ _ j p f g hh he _ _ hg hf comm ker t ht div clear
  constructor
  · apply hh (I → E) N g _ hg
    intro X Y _ _ _ _ a b ha
    choose c hc using fun k : I => he X Y a ((LinearMap.proj k).comp b) ha
    refine ⟨LinearMap.pi c, ?_⟩
    ext x k
    exact DFunLike.congr_fun (hc k) x
  refine ⟨hf, ?_⟩
  intro n hn
  obtain ⟨x,rfl⟩ := hg n
  obtain ⟨k,hk⟩ := clear x
  induction k generalizing x with
  | zero =>
    simp only [pow_zero, one_smul] at hk
    obtain ⟨a,rfl⟩ := hk
    exact ⟨1, by simpa, by simpa only [one_smul] using (show g (prodMap j I a) ∈ LinearMap.range f from ⟨p a,(comm a).symm⟩)⟩
  | succ k ih =>
    rw [pow_succ, mul_smul] at hk
    by_cases h : g (t • x) = 0
    · obtain ⟨a,ha,ea⟩ := ker _ h
      obtain ⟨b,rfl⟩ := div a ha
      rw [map_smul] at ea
      have eq : prodMap j I b = x := funext fun i => ht (congrFun ea i)
      subst x
      exact ⟨1, by simpa, by simpa only [one_smul] using (show g (prodMap j I b) ∈ LinearMap.range f from ⟨p b,(comm b).symm⟩)⟩
    · obtain ⟨r,hr,hm⟩ := ih (t • x) h hk
      rw [map_smul, smul_smul] at hr hm
      exact ⟨r*t,hr,hm⟩
