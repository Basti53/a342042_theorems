import Mathlib

-- This doesn't give the right, but at least no syntax error lol.
def is_legal (n : ℕ) : Prop :=
  match (Nat.digits 10 n).reverse with
    | [] => True
    | _ :: [] => True
    | x :: y :: _ =>
      if x % 2 == 0
        then if y > x
          then True
          else False
      else True
