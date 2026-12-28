import Cover
import Expansion
namespace Tiles
open Finset
variable {n : ℕ} {v : Index n → HszWord n → ℂ}

lemma extendConst (hv : ∀ k, hszComplement (v k)) (a : Index n → ℂ) (c : ℂ)
    (h : ∀ b, combine v a (binary b) = c) (x : HszWord n) (hx : x ≠ center n) :
    combine v a x = c := by
  obtain ⟨b,hb⟩ := covered hx
  rw [← h b]
  apply sum_congr rfl
  intro k _
  rw [(hv k).2 b x _ hb (tile_binary b)]

noncomputable def samples (v : Index n → HszWord n → ℂ) :
    (Index n → ℂ) →ₗ[ℂ] ((Fin n → Bool) → ℂ) where
  toFun a b := combine v a (binary b)
  map_add' a b := by
    funext x
    simp [combine,add_mul,sum_add_distrib]
  map_smul' t a := by
    funext x
    simp [combine,mul_sum,mul_assoc]

lemma samples_inj (hv : ∀ k, hszComplement (v k)) (hn : ∀ k, v k ≠ 0)
    (ho : ∀ k l, k ≠ l → (∑ x, star (v k x) * v l x) = 0) :
    Function.Injective (samples v) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro a ha
  have h := extendConst hv a 0 (congrFun ha)
  have z (x : HszWord n) : combine v a x = 0 := by
    by_cases hx : x = center n
    · subst x
      have e := sum_combine hv a
      rwa [sum_eq_single (center n) (fun b _ hb => h b hb) (by simp)] at e
    exact h x hx
  funext k
  have d := diagonal ho a k
  rw [scale_eq] at d
  simp only [z,mul_zero,sum_const_zero] at d
  have pos := scale_pos (hn k)
  exact (mul_eq_zero.mp d.symm).resolve_right (by exact_mod_cast pos.ne')
end Tiles
namespace Tiles
variable {n : ℕ} {v : Index n → HszWord n → ℂ}
lemma expandOnes (hv : ∀ k, hszComplement (v k)) (hn : ∀ k, v k ≠ 0)
    (ho : ∀ k l, k ≠ l → (∑ x, star (v k x) * v l x) = 0) :
    ∃ a, ∀ x ≠ center n, combine v a x = 1 := by
  have h : Module.finrank ℂ (Index n → ℂ) = Module.finrank ℂ ((Fin n → Bool) → ℂ) := by
    simp [Index]
  have surj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank h).mp (samples_inj hv hn ho)
  obtain ⟨a,ha⟩ := surj (fun _ => 1)
  exact ⟨a,extendConst hv a 1 (congrFun ha)⟩
end Tiles
