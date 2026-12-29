import Sieve

namespace Sharp

def step (i : ℕ) := bif Nat.ble 4 i then 60 else 0

def bits (p t d H : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, x => (1 <<< (((x+d) % p) % H)) ||| bits p t d H n ((x*t) % p)

/-- After the initial value x, one full period n suffices. -/
def closes (p t x n : ℕ) :=
  Nat.blt 0 n && Nat.beq (x*t % p) ((x*t % p)*t^n % p)

def block (r b i s c j a d p u v H : ℕ) : Bool :=
  let x := r*b^i % p
  let y := s*c^j % p
  let t := b^(step i) % p
  let w := c^(step j) % p
  closes p t x u && closes p w y v &&
  Nat.beq ((bits p t a H (u+1) x) &&& (bits p w d H (v+1) y)) 0

end Sharp
