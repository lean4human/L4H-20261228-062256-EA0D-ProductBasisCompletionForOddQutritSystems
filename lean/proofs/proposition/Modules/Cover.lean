import Cycle
namespace Tiles
variable {n : ℕ}

def binary (c : Fin n → Bool) : HszWord n := fun i => if c i then 2 else 0

lemma tile_binary (c : Fin n → Bool) : hszTile c (binary c) :=
  fun _ => Or.inl rfl

def prev (i : Fin n) : Fin n :=
  ⟨if i.val = 0 then n-1 else i.val-1,by split <;> omega⟩

lemma prev_spec (i : Fin n) : ((prev i).val+1)%n=i.val := by
  dsimp [prev]
  split
  · rw [Nat.sub_add_cancel (by omega : 1 ≤ n),Nat.mod_self]
    omega
  · rw [Nat.sub_add_cancel (by omega : 1 ≤ i.val),Nat.mod_eq_of_lt i.isLt]

lemma offset_prev {i j : Fin n} (h : j ≠ i) :
    offset j (prev i) + 1 = offset j i := by
  have : j.val ≠ i.val := fun e => h (Fin.ext e)
  unfold offset prev
  dsimp only
  split_ifs <;> omega

lemma covered {x : HszWord n} (hx : x ≠ center n) :
    ∃ c : Fin n → Bool, hszTile c x := by
  classical
  have ne : ∃ j, x j ≠ 1 := by
    by_contra! h
    exact hx (funext h)
  let s := Finset.univ.filter fun j => x j ≠ 1
  have hs : s.Nonempty := by
    obtain ⟨j,hj⟩ := ne
    exact ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩⟩
  have m (i : Fin n) := Finset.exists_min_image s (fun j => offset j i) hs
  choose a ha hm using m
  let c := fun i => spin (a i) (decide (x (a i) = 2)) i
  refine ⟨c,?_⟩
  intro i
  by_cases h : x i = 1
  · have d (j : Fin n) (hj : j ∈ s) : offset j (prev i)+1=offset j i :=
      offset_prev (by rintro rfl; exact (Finset.mem_filter.mp hj).2 h)
    have e : a i = a (prev i) := by
      have u := hm i _ (ha (prev i))
      have v := hm (prev i) _ (ha i)
      have eq : offset (a i) i = offset (a (prev i)) i := by
        have := d _ (ha i)
        have := d _ (ha (prev i))
        omega
      apply Fin.ext
      unfold offset at eq
      split_ifs at eq <;> omega
    refine Or.inr ⟨h,prev i,prev_spec i,?_⟩
    unfold c spin stepBit
    rw [← e]
    have := d _ (ha i)
    cases decide (x (a i) = 2) <;> split_ifs <;> first | omega | decide
  · have b := hm i i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
    have e : a i = i := by
      apply Fin.ext
      unfold offset at b
      split_ifs at b <;> omega
    left
    unfold c
    rw [e,spin_self]
    split <;> rename_i he <;> simp at he <;> omega
end Tiles
