import Mathlib

def list_is_legal : List ℕ -> Bool
  | [] => true
  | _ :: [] => true
  | x :: y :: xs =>
    if x % 2 == 0
      then if y > x
        then list_is_legal (y :: xs)
        else false
      else list_is_legal (y :: xs)

def is_legal (n : ℕ) : Bool :=
  list_is_legal (Nat.digits 10 n).reverse

lemma list_of_nines_is_legal (n : ℕ) : list_is_legal (List.replicate n 9) := by
  induction n with
    | zero => decide
    | succ n hyp =>
      cases n with
        | zero => decide
        | succ m =>
          rw [List.replicate_succ, List.replicate_succ]
          simp [list_is_legal]
          rw [← List.replicate_succ]
          exact hyp

lemma nines_are_legal (n : ℕ) : is_legal (10^n - 1) := by
  rw [is_legal]
  have claim1 : Nat.digits 10 (10^n - 1) = List.replicate n 9 := by
    induction n with
      | zero => decide
      | succ n hyp =>
        have hyp_eq : 10^(n + 1) - 1 = 9 + 10*(10^n - 1) := by
          have h : 1 ≤ 10^n := by apply Nat.one_le_pow n 10 (by decide)
          rw [pow_succ]
          omega
        rw [hyp_eq]
        rw [Nat.digits_add 10 (by decide) 9 (10^n - 1) (by decide) (by omega), List.replicate_succ, hyp]
  rw [claim1, List.reverse_replicate]
  exact list_of_nines_is_legal n

def two_consecutive_are_legal (n : ℕ) (m : ℕ) : Bool :=
  list_is_legal ((Nat.digits 10 n).reverse ++ (Nat.digits 10 m).reverse) == true

-- First attempt at defining the sequence:
def a : ℕ → ℕ
  | 0 => 0
  | n + 1 =>
    let prev : ∀ k < n + 1, ℕ := fun k hk => a k
    have h : ∃ m, two_consecutive_are_legal (a n) m ∧ ∀ k (hk : k < n + 1), prev k hk ≠ m := by
      sorry
    Nat.find h
