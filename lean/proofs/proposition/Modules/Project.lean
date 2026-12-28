import Expansion
import PinValue
namespace Tiles
open Finset
variable {n : ℕ} {v : Index n → HszWord n → ℂ}

lemma centerFormula (hv : ∀ k, hszComplement (v k))
    {a : Index n → ℂ} (ha : ∀ x ≠ center n, combine v a x = 1)
    (x : HszWord n) :
    combine v a x = 1 - if x = center n then (Fintype.card (HszWord n) : ℂ) else 0 := by
  by_cases e : x = center n
  · subst x
    have eq (y : HszWord n) :
        1 - combine v a y = if y = center n then 1 - combine v a (center n) else 0 := by
      split
      · subst y; rfl
      · rw [ha y (by assumption),sub_self]
    have h := sum_congr (s₁:=univ) rfl (fun y _ => eq y)
    rw [sum_sub_distrib,sum_combine hv a] at h
    simp at h
    rw [ite_eq_left rfl]
    simp only [HszWord,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat]
    linear_combination h
  · rw [ha x e,ite_eq_right e,sub_zero]

lemma coefficient (hv : ∀ k, hszComplement (v k))
    (ho : ∀ k l, k ≠ l → (∑ x, star (v k x) * v l x) = 0)
    {a : Index n → ℂ} (ha : ∀ x ≠ center n, combine v a x = 1) (k : Index n) :
    a k * ((∑ x, Complex.normSq (v k x) : ℝ) : ℂ) =
      -star (v k (center n)) * (Fintype.card (HszWord n) : ℂ) := by
  rw [← scale_eq,← diagonal ho]
  simp only [centerFormula hv ha,mul_sub,mul_one,mul_ite,mul_zero,sum_sub_distrib]
  have h : ∑ x, star (v k x) = 0 := by
    rw [Complex.star_def,← map_sum,(hv k).1,map_zero]
  rw [h]
  simp

lemma signedTerm {r t : ℝ} {a c p : ℂ} (hr : 0 < r) (ht : 0 ≤ t)
    (h : a * (r : ℂ) = -star c * (t : ℂ))
    (hp : c ≠ 0 → p = 0 ∨ p = c) : (a*p).re ≤ 0 := by
  have e : a = (-star c * (t : ℂ)) / r :=
    (eq_div_iff (by exact_mod_cast hr.ne' : (r:ℂ) ≠ 0)).mpr h
  rw [e]
  by_cases z : c = 0
  · simp [z]
  rcases hp z with h0|h0
  · simp [h0]
  rw [h0,div_mul_eq_mul_div,show -star c * (t:ℂ) * c = -(c * star c)*t by ring,
    Complex.star_def,Complex.mul_conj,Complex.div_ofReal_re]
  simp only [← Complex.ofReal_neg,← Complex.ofReal_mul,Complex.ofReal_re]
  exact div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Complex.normSq_nonneg _)) ht) hr.le
end Tiles
