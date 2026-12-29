import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Dist

/-!
Generic finite verification with a sorted index list.
Equality of two bit masks proves coverage.
Adjacent order lets each inner scan stop at the first key too large.
A verified row handles both orientations of each distinct close pair.
-/
namespace Sieve

def mask : List Nat → Nat
  | [] => 0
  | i::xs => (1 <<< i) ||| mask xs

def headOK (key : Nat → Nat) (i : Nat) : List Nat → Bool
  | [] => true
  | j::_ => Nat.ble (key i) (key j)

def ordered (key : Nat → Nat) : List Nat → Bool
  | [] => true
  | i::xs => headOK key i xs && ordered key xs

def scan (k : Nat) (key : Nat → Nat) (test : Nat → Nat → Bool) (i : Nat) :
    List Nat → Bool
  | [] => true
  | j::xs =>
    bif Nat.ble (key j) (key i + k) then
      (test i j && test j i) && scan k key test i xs
    else true

def scans (k : Nat) (key : Nat → Nat) (test : Nat → Nat → Bool) :
    List Nat → Bool
  | [] => true
  | i::xs => scan k key test i xs && scans k key test xs

variable {n k i j : ℕ} {key : ℕ → ℕ} {test : ℕ → ℕ → Bool} {xs : List ℕ}

theorem mem_mask (h : (mask xs).testBit i = true) : i ∈ xs := by
  induction xs with
  | nil => simp [mask] at h
  | cons j xs ih =>
    rw [mask,Nat.testBit_or,Nat.one_shiftLeft,Nat.testBit_two_pow,
      Bool.or_eq_true,decide_eq_true_iff] at h
    rcases h with e|e
    · exact List.mem_cons.mpr (.inl e.symm)
    · exact List.mem_cons.mpr (.inr (ih e))

theorem covered (h : mask xs = (1 <<< n)-1) (hi : i < n) : i ∈ xs := by
  apply mem_mask
  rw [h,Nat.one_shiftLeft,Nat.testBit_two_pow_sub_one]
  exact decide_eq_true hi

theorem lower (h : ordered key xs = true) (hh : headOK key i xs = true)
    (hj : j ∈ xs) : key i ≤ key j := by
  induction xs generalizing i with
  | nil => simp at hj
  | cons a xs ih =>
    rw [headOK,Nat.ble_eq] at hh
    rw [ordered,Bool.and_eq_true] at h
    rcases List.mem_cons.mp hj with e|e
    · exact e.symm ▸ hh
    · exact Nat.le_trans hh (ih h.2 h.1 e)

theorem scanned (ho : ordered key xs = true) (hs : scan k key test i xs = true)
    (hj : j ∈ xs) (hc : key j ≤ key i + k) :
    test i j = true ∧ test j i = true := by
  induction xs with
  | nil => simp at hj
  | cons a xs ih =>
    rw [ordered,Bool.and_eq_true] at ho
    have ha : key a ≤ key i + k := by
      rcases List.mem_cons.mp hj with e|e
      · exact e ▸ hc
      · exact Nat.le_trans (lower ho.2 ho.1 e) hc
    rw [scan,Nat.ble_eq.mpr ha] at hs
    change (test i a && test a i && scan k key test i xs) = true at hs
    rw [Bool.and_eq_true,Bool.and_eq_true] at hs
    rcases List.mem_cons.mp hj with e|e
    · exact e.symm ▸ hs.1
    · exact ih ho.2 hs.2 e

theorem all_close (ho : ordered key xs = true) (hs : scans k key test xs = true)
    (hi : i ∈ xs) (hj : j ∈ xs) (hne : i ≠ j)
    (hclose : Nat.dist (key i) (key j) ≤ k) : test i j = true := by
  induction xs with
  | nil => simp at hi
  | cons a xs ih =>
    rw [ordered,Bool.and_eq_true] at ho
    rw [scans,Bool.and_eq_true] at hs
    unfold Nat.dist at hclose
    rcases List.mem_cons.mp hi with ei|ei
    · subst a
      have hh := (List.mem_cons.mp hj).resolve_left (Ne.symm hne)
      exact (scanned ho.2 hs.1 hh (by omega)).1
    rcases List.mem_cons.mp hj with ej|ej
    · subst a
      exact (scanned ho.2 hs.1 ei (by omega)).2
    exact ih ho.2 hs.2 ei ej

end Sieve
/-!
Comparison sorting only suggests the index order. Kernel-checked scans
then verify the coverage, the order and every required close pair.
The merge fuel and sort key need no correctness hypotheses.
-/
namespace Sieve

def verifyPlain (n k : Nat) (key : Nat → Nat) (test : Nat → Nat → Bool) (xs : List Nat) : Bool :=
  Nat.beq (mask xs) ((1 <<< n)-1) && ordered key xs && scans k key test xs

theorem verifyPlain_sound {n k i j : ℕ} {key : ℕ → ℕ} {test : ℕ → ℕ → Bool} {xs : List ℕ}
    (h : verifyPlain n k key test xs = true)
    (hi : i < n) (hj : j < n) (hne : i ≠ j)
    (hclose : Nat.dist (key i) (key j) ≤ k) : test i j = true := by
  rw [verifyPlain,Bool.and_eq_true,Bool.and_eq_true,Nat.beq_eq] at h
  exact all_close h.1.2 h.2 (covered h.1.1 hi) (covered h.1.1 hj) hne hclose

noncomputable def merge (key : Nat → Nat) := Nat.rec
  (motive := fun _ => List Nat → List Nat → List Nat)
  (fun _ _ => [])
  (fun _ go xs ys =>
    match xs, ys with
    | [], other => other
    | other, [] => other
    | x::xt, y::yt =>
      bif Nat.ble (key x) (key y) then x :: go xt (y::yt)
      else y :: go (x::xt) yt)

noncomputable def propose (key : Nat → Nat) := Nat.rec
  (motive := fun _ => Nat → Nat → List Nat)
  (fun a _ => [a])
  (fun _ go a n =>
    bif Nat.ble n 1 then [a]
    else
      let m := Nat.div n 2
      merge key n (go a m) (go (Nat.add a m) (Nat.sub n m)))

end Sieve
