import Center
namespace Tiles
open Finset
variable {n : ℕ}
abbrev Index (n : ℕ) := Fin (2^n)

def combine (v : Index n → HszWord n → ℂ) (a : Index n → ℂ) (x : HszWord n) :=
  ∑ k, a k * v k x

lemma sum_combine {v : Index n → HszWord n → ℂ} (hv : ∀ k, hszComplement (v k))
    (a : Index n → ℂ) : ∑ x, combine v a x = 0 := by
  unfold combine
  rw [sum_comm]
  apply sum_eq_zero
  intro i _
  rw [← mul_sum,(hv i).1,mul_zero]

lemma diagonal {v : Index n → HszWord n → ℂ}
    (ho : ∀ k l, k ≠ l → (∑ x, star (v k x) * v l x) = 0)
    (a : Index n → ℂ) (k : Index n) :
    (∑ x, star (v k x) * combine v a x) = a k * ∑ x, star (v k x) * v k x := by
  unfold combine
  simp only [mul_sum]
  rw [sum_comm,sum_eq_single k]
  · apply sum_congr rfl
    intro x _
    ring
  · intro j _ hn
    simp only [mul_left_comm (star (v k _)) (a j)]
    rw [← mul_sum,ho k j hn.symm,mul_zero]
  · simp

lemma scale_pos {w : HszWord n → ℂ} (hw : w ≠ 0) :
    0 < ∑ x, Complex.normSq (w x) := by
  obtain ⟨x,hx⟩ := Function.ne_iff.mp hw
  exact sum_pos' (fun i _ => Complex.normSq_nonneg _) ⟨x,mem_univ _,Complex.normSq_pos.mpr hx⟩

lemma scale_eq (w : HszWord n → ℂ) :
    (∑ x, star (w x) * w x) = ((∑ x, Complex.normSq (w x) : ℝ) : ℂ) := by
  rw [Complex.ofReal_sum]
  apply sum_congr rfl
  intro x _
  rw [Complex.star_def,mul_comm,Complex.mul_conj]
end Tiles
