import Mathlib

def wishpool_target_prop : Prop :=
  let b : ℕ → ℤ := fun n =>
    (Nat.card {a : Fin (n + 1) → Fin 2 → Fin 4 //
      ∀ (i : Fin n) (j : Fin 1),
        Int.natAbs (((a i.castSucc j.castSucc).val : ℤ) + ((a i.succ j.succ).val : ℤ) -
          (((a i.castSucc j.succ).val : ℤ) + ((a i.succ j.castSucc).val : ℤ))) = 4} : ℤ)
  ∀ m : ℕ, b (m + 4) = 2 * b (m + 3) + 3 * b (m + 2) - 6 * b (m + 1)
