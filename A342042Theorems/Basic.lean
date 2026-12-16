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
