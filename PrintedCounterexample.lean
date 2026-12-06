import Std
import Std.Internal.Rat

/-! Literal size-three case of Evans–Hendel, Conjecture 13.1.
The boundary recurrence below is written separately from the table transcription.
This file does not formalize the arbitrary-size determinant or the proof
that all finite networks agree with the half-plane calculation.
-/

abbrev Resistance := Std.Internal.Rat

def split (a b : Resistance) : Resistance × Resistance :=
  (a*b/(a+2*b), b*b/(a+2*b))

def reduce (r : Nat → Resistance × Resistance) (k : Nat) :
    Resistance × Resistance :=
  let (a,b) := r k
  let (x,y) := split a b
  let (an,bn) := r (k+1)
  let xn := (split an bn).1
  let horizontal :=
    match k with
    | 0 => 2*x
    | h+1 =>
       let (ap,bp) := r h
       2*x+x*x/(split ap bp).2
  (horizontal,xn+2*y)

def layer : Nat → Nat → Resistance × Resistance
  | 0 => fun _ => (1,1)
  | n+1 => reduce (layer n)

def L (s : Nat) : Resistance := (layer s 0).1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem boundary_entries :
    (L 1, L 2, L 3, L 4, L 5, L 6) =
    (2/3, 1/2, 13/32, 89/256, 2521/8192, 18263/65536) := by
  decide

def twoPow (n : Nat) : Resistance := Std.Internal.mkRat (Int.ofNat (2^n)) 1

def publishedN (s : Nat) : Resistance :=
  match s with
  | 2 => (1/2) * twoPow 1
  | 3 => (13/32) * twoPow 5
  | 4 => (89/256) * twoPow 9
  | 5 => (2521/8192) * twoPow 13
  | 6 => (18263/65536) * twoPow 17
  | _ => 0

def leadingDet3 (a b c d e : Resistance) : Resistance :=
  a*(c*e-d*d)-b*(b*e-d*c)+c*(b*d-c*c)

theorem printed_dimension_three_value :
    leadingDet3 (publishedN 2) (publishedN 3) (publishedN 4)
      (publishedN 5) (publishedN 6) = 729 := by decide

theorem printed_dimension_three_not_claimed_value :
    leadingDet3 (publishedN 2) (publishedN 3) (publishedN 4)
      (publishedN 5) (publishedN 6) ≠ 9 := by decide

#print axioms boundary_entries
#print axioms printed_dimension_three_not_claimed_value
