import Target
import Mathlib.Tactic
namespace Tiles
variable {n : ℕ}

def center (n : ℕ) : HszWord n := fun _ => 1

def mix (A : Finset (Fin n)) (x y : HszWord n) : HszWord n :=
  fun i => if i ∈ A then x i else y i

lemma rectangle {A : Finset (Fin n)} {v : HszWord n → ℂ}
    (h : hszProduct A v) (x y : HszWord n) :
    v (mix A x y) * v (mix A y x) = v x * v y := by
  obtain ⟨f,g,h⟩ := h
  have a (x y : HszWord n) :
      v (mix A x y) = f (fun i => x i.val) * g (fun i => y i.val) := by
    rw [h]
    congr 1
    · congr 1
      funext i
      simp [mix,i.property]
    · congr 1
      funext i
      simp [mix,i.property]
  rw [a,a,h x,h y]
  ring

def pin (i : Fin n) (b : Bool) : HszWord n :=
  fun k => if k = i then (if b then 2 else 0) else 1

lemma pin_pair {A : Finset (Fin n)} {v : HszWord n → ℂ}
    (h : hszProduct A v) {i j : Fin n} (hi : i ∈ A) (hj : j ∉ A)
    (a b : Bool) :
    v (mix A (pin i a) (pin j b)) * v (center n) = v (pin i a) * v (pin j b) := by
  have e : mix A (pin j b) (pin i a) = center n := by
    funext k
    by_cases hk : k ∈ A
    · have ne : k ≠ j := by rintro rfl; contradiction
      simp [mix,hk,pin,ne,center]
    · have ne : k ≠ i := by rintro rfl; contradiction
      simp [mix,hk,pin,ne,center]
  simpa only [e] using rectangle h (pin i a) (pin j b)

theorem forced {a b c d : ℂ} (hc : c ≠ 0)
    (h : a*c=a*b) (k : b*c=d*b) (l : d*c=d*a) :
    a = 0 ∨ a = c := by
  by_cases ha : a=0
  · exact Or.inl ha
  have e := mul_left_cancel₀ ha h
  have f := mul_left_cancel₀ (show b ≠ 0 from e ▸ hc) (k.trans (mul_comm d b))
  exact Or.inr (mul_left_cancel₀ (show d ≠ 0 from f ▸ hc) l).symm
end Tiles
