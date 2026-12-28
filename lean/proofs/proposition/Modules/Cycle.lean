import Center
namespace Tiles
variable {n : ℕ}

def stepBit (b : Bool) (k : ℕ) : Bool := if k%2=0 then b else !b

def offset (i j : Fin n) : ℕ :=
  if i.val ≤ j.val then j.val-i.val else n-i.val+j.val

def spin (i : Fin n) (b : Bool) (j : Fin n) := stepBit b (offset i j)

lemma spin_self (i : Fin n) (b : Bool) : spin i b i = b := by
  simp [spin,offset,stepBit]

lemma flipAt (i j : Fin n) (hne : j ≠ i) (a : Bool) :
    ∃ k : Fin n, (k.val + 1) % n = j.val ∧ spin i a k ≠ spin i a j := by
  have ne : j.val ≠ i.val := fun e => hne (Fin.ext e)
  let k : Fin n := ⟨if j.val = 0 then n-1 else j.val-1,by split <;> omega⟩
  have s : (k.val+1)%n=j.val := by
    dsimp [k]
    split
    · rw [Nat.sub_add_cancel (by omega : 1 ≤ n),Nat.mod_self]
      omega
    · rw [Nat.sub_add_cancel (by omega : 1 ≤ j.val),Nat.mod_eq_of_lt j.isLt]
  have r : offset i k + 1 = offset i j := by
    unfold offset
    dsimp [k]
    split_ifs <;> omega
  refine ⟨k,s,?_⟩
  unfold spin stepBit
  split_ifs <;> first | omega | cases a <;> decide

lemma single_tile (i : Fin n) (a : Bool) : hszTile (spin i a) (pin i a) := by
  intro k
  by_cases h : k=i
  · subst k
    exact Or.inl (by simp [pin,spin_self])
  · exact Or.inr ⟨by simp [pin,h],flipAt i k h a⟩

lemma spin_return (hn : n%2=1) {i j : Fin n} (ne : i ≠ j) (a : Bool) :
    spin j (spin i a j) i = !a := by
  have h : i.val ≠ j.val := fun e => ne (Fin.ext e)
  have r : offset i j + offset j i = n := by
    unfold offset
    split_ifs <;> omega
  unfold spin stepBit
  split_ifs <;> first | omega | cases a <;> decide
end Tiles
