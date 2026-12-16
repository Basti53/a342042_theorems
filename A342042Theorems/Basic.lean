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

-- This doesn't give the right, but at least no syntax error lol.
def is_legal (n : ℕ) : Bool :=
  list_is_legal (Nat.digits 10 n).reverse
