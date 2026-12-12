-- trureturing-ref: 5f1bb01d92f79c036c93b564d2a7931573620ef4
import Target
import D5.S3.Combinatorics.TraceAvoidingArrays.Recurrence.HardinA235289Recurrence

open D5.S3.Combinatorics.TraceAvoidingArrays.Recurrence.HardinA235289Recurrence
open scoped BigOperators

private theorem fiberCard (p : Profile 1) : b p = (p 0).val + 1 := by
  have firstEdge (r : Fiber p) : (r.val 0).val + (r.val 1).val = (p 0).val :=
    r.property 0
  let first (r : Fiber p) : Fin ((p 0).val + 1) :=
    ⟨(r.val 0).val, by
      have h := firstEdge r
      omega⟩
  let row (x : Fin ((p 0).val + 1)) (j : Fin 2) : Fin 4 :=
    if j = 0 then
      ⟨x.val, by
        have hx := x.isLt
        have hp := (p 0).isLt
        omega⟩
    else
      ⟨(p 0).val - x.val, by
        have hp := (p 0).isLt
        omega⟩
  have leftVal (x : Fin ((p 0).val + 1)) : (row x 0).val = x.val := by
    simp [row]
  have rightVal (x : Fin ((p 0).val + 1)) : (row x 1).val = (p 0).val - x.val := by
    have h : (1 : Fin 2) ≠ 0 := by decide
    simp only [row, if_neg h]
  let e : Fiber p ≃ Fin ((p 0).val + 1) :=
    { toFun := first
      invFun := fun x => ⟨row x, by
        intro j
        rw [Subsingleton.elim j (0 : Fin 1)]
        change (row x 0).val + (row x 1).val = (p 0).val
        rw [leftVal, rightVal]
        have hx := x.isLt
        omega⟩
      left_inv := by
        intro r
        apply Subtype.ext
        change row (first r) = r.val
        funext j
        apply Fin.ext
        fin_cases j
        · exact leftVal (first r)
        · change (row (first r) 1).val = (r.val 1).val
          rw [rightVal]
          change (p 0).val - (r.val 0).val = (r.val 1).val
          have h := firstEdge r
          omega
      right_inv := by
        intro x
        apply Fin.ext
        exact leftVal x }
  change Nat.card (Fiber p) = _
  rw [Nat.card_congr e, Nat.card_fin]

private noncomputable def signedProfileCount (p : Profile 1) (h : ℕ) : ℤ := profileCount p h

private theorem profileCubic (p : Profile 1) (h : ℕ) :
    signedProfileCount p (h + 3) = 2 * signedProfileCount p (h + 2) +
      3 * signedProfileCount p (h + 1) - 6 * signedProfileCount p h := by
  have hflip : b (flip p) = 3 - (p 0).val := by
    rw [fiberCard]
    simp only [D5.S3.Combinatorics.TraceAvoidingArrays.Recurrence.HardinA235289Recurrence.flip,
      Fin.val_rev]
    have hp := (p 0).isLt
    omega
  by_cases hmid : (p 0).val = 1
  · have h1 : b p = 2 := by rw [fiberCard, hmid]
    have h2 : b (flip p) = 2 := by rw [hflip, hmid]
    have step (m : ℕ) : signedProfileCount p (m + 1) = 2 * signedProfileCount p m := by
      unfold signedProfileCount
      simp only [profileCount_eq_pow p 2 h1 h2, pow_succ]
      push_cast <;> ring
    have next : signedProfileCount p (h + 3) = 2 * signedProfileCount p (h + 2) :=
      step (h + 2)
    linear_combination next - 3 * step h
  · have hp : (p 0).val = 0 ∨ (p 0).val = 2 := by
      have hlt := (p 0).isLt
      omega
    have hmul : b p * b (flip p) = 3 := by
      rw [fiberCard p, hflip]
      rcases hp with hzero | htwo
      · rw [hzero]
      · rw [htwo]
    have step (m : ℕ) : signedProfileCount p (m + 2) = 3 * signedProfileCount p m := by
      unfold signedProfileCount
      rw [profileCount_two_step, hmul]
      push_cast <;> rfl
    have next : signedProfileCount p (h + 3) = 3 * signedProfileCount p (h + 1) :=
      step (h + 1)
    linear_combination next - 2 * step h

theorem wishpool_solution : wishpool_target_prop := by
  intro m
  change T ((m + 3) + 1) 1 = 2 * T ((m + 2) + 1) 1 +
    3 * T ((m + 1) + 1) 1 - 6 * T (m + 1) 1
  have sum (n : ℕ) : T (n + 1) 1 = ∑ p : Profile 1, 2 * signedProfileCount p (n + 2) :=
    literal_sum n 0
  rw [sum (m + 3), sum (m + 2), sum (m + 1), sum m]
  calc
    _ = ∑ p : Profile 1,
        (2 * (2 * signedProfileCount p (m + 2 + 2)) +
          3 * (2 * signedProfileCount p (m + 2 + 1)) - 6 * (2 * signedProfileCount p (m + 2))) := by
      apply Finset.sum_congr rfl
      intro p _
      have hp : signedProfileCount p (m + 3 + 2) =
          2 * signedProfileCount p (m + 2 + 2) +
          3 * signedProfileCount p (m + 2 + 1) - 6 * signedProfileCount p (m + 2) :=
        profileCubic p (m + 2)
      linear_combination 2 * hp
    _ = _ := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
