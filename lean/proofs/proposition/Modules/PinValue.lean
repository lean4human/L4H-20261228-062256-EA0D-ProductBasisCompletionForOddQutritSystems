import Cycle
namespace Tiles
variable {n : ℕ} {A : Finset (Fin n)} {v : HszWord n → ℂ}

lemma jump {i j : Fin n} (hi : i ∈ A) (hj : j ∉ A)
    (hv : hszComplement v) (hp : hszProduct A v)
    (a : Bool) (ha : v (pin i a) ≠ 0) :
    v (pin j (spin i a j)) = v (center n) := by
  have h : hszTile (spin i a) (mix A (pin i a) (pin j (spin i a j))) := by
    intro k
    by_cases g : k ∈ A
    · simp only [mix,ite_eq_left g]
      exact single_tile i a k
    · simp only [mix,ite_eq_right g]
      by_cases e : k=j
      · subst k
        exact Or.inl (by simp [pin])
      · have ne : k ≠ i := by rintro rfl; contradiction
        exact Or.inr ⟨by simp [pin,e],flipAt i k ne a⟩
  have e := pin_pair hp hi hj a (spin i a j)
  rw [hv.2 _ _ _ h (single_tile i a)] at e
  exact (mul_left_cancel₀ ha e).symm

lemma swapProduct (hp : hszProduct A v) : hszProduct Aᶜ v := by
  obtain ⟨f,g,h⟩ := hp
  refine ⟨fun x => g (fun i => x ⟨i.val,Finset.mem_compl.mpr i.property⟩),
    fun x => f (fun i => x ⟨i.val,fun hi => Finset.mem_compl.mp hi i.property⟩),?_⟩
  intro x
  rw [h,mul_comm]

lemma pinValue (hn : n%2=1) {i j : Fin n} (hi : i ∈ A) (hj : j ∉ A)
    (hv : hszComplement v) (hp : hszProduct A v) (hc : v (center n) ≠ 0)
    (a : Bool) : v (pin i a) = 0 ∨ v (pin i a) = v (center n) := by
  have ne : i ≠ j := by rintro rfl; contradiction
  have next (b : Bool) (hb : v (pin i b) ≠ 0) : v (pin i (!b)) = v (center n) := by
    have h := jump hi hj hv hp b hb
    have h' := jump (Finset.mem_compl.mpr hj) (show i ∉ Aᶜ from by simp [hi])
      hv (swapProduct hp) (spin i b j) (h ▸ hc)
    rwa [spin_return hn ne] at h'
  by_cases ha : v (pin i a) = 0
  · exact Or.inl ha
  · have t := next a ha
    exact Or.inr (by simpa using next (!a) (t ▸ hc))
end Tiles
