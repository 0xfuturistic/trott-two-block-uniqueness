import OrbitDefs
import Periods

namespace Sharp
open Close (M period)

-- Index I encodes one offset and one of the 63 exponent representatives.
def off (I : ℕ) := Nat.add (Nat.div I 63) 1
def expn (I : ℕ) := Nat.add (I%63) 1
def base (k I : ℕ) := k*k+off I
def residue (k I : ℕ) := (off I * (base k I)^(expn I)) % M
def key (k I : ℕ) := Nat.min (residue k I) (M-residue k I)
def threshold (k I J : ℕ) := off J * base k J - off I * base k I
def delta (k I J : ℕ) := (residue k I + M + threshold k I J - residue k J) % M
def radius (k : ℕ) := k*(k*k+k)+2*(k*k-(if k=2 then 1 else 0))

-- Suggested modulus, two periods, and number of possible bit positions.
abbrev Witness := ℕ → ℕ → ℕ → ℕ × ℕ × ℕ × ℕ
def test (W : Witness) (k I J : ℕ) :=
  bif Nat.blt (off I) (off J) then
    bif Nat.blt 0 (delta k I J) && Nat.blt (delta k I J) (2*threshold k I J+2*(k*k-(if k=2 then 1 else 0))) then
      let (p,u,v,H) := W k I J
      block (off I) (base k I) (expn I) (off J) (base k J) (expn J)
        (threshold k I J) (delta k I J) p u v H
    else true
  else true

-- 63·28 < 2^11. The proposed order is independently checked by verifyPlain.
noncomputable def result (W : Witness) (k : ℕ) :=
  period k k && Sieve.verifyPlain (63*k) (radius k) (key k) (test W k)
    (Sieve.propose (key k) 11 0 (63*k))
def Complete (W : Witness) (n : ℕ) : Prop := ∀ k, 2 ≤ k → k < n → result W k = true
end Sharp
