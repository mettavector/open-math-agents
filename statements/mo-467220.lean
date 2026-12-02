import Mathlib

/-!
# An exponentially sized NP-complete subclass of strict 3-SAT

Source: https://mathoverflow.net/questions/467220 (Logan).
Credit: @mettavector

Count labeled sets of clauses, as in the source. An exponential rate means
constant multiples of a fixed base greater than one for all large variable
counts. The construction in desk note 1023579 achieves exactly 2^n.
NP-hardness is stated as a uniform polynomial-time many-one reduction from
ordinary strict 3-SAT. Polynomial-time recognition of the subclass and
the assignment verifier for 3-SAT give its membership in NP. The second
part covers the source's fixed-window question in the given variable order.
-/

namespace OMA.S_mo_467220

abbrev Bits := List Bool

/-- Three distinct variables in increasing order with their negation bits. -/
structure Clause (n : ℕ) where
  a : Fin n
  b : Fin n
  c : Fin n
  ab : a < b
  bc : b < c
  sa : Bool
  sb : Bool
  sc : Bool
  deriving DecidableEq

abbrev Formula (n : ℕ) := Finset (Clause n)

def Unary (n : ℕ) : Bits := List.replicate n true ++ [false]

def clauseBits {n : ℕ} (k : Clause n) : Bits :=
  Unary k.a.val ++ [k.sa] ++ Unary k.b.val ++ [k.sb] ++ Unary k.c.val ++ [k.sc]

/-- The input names the ambient size in unary and serializes a list of
distinct clauses. Reordering clauses gives the same counted formula. -/
def Encodes {n : ℕ} (F : Formula n) (w : Bits) : Prop :=
  ∃ cs : List (Clause n), cs.Nodup ∧ cs.toFinset = F ∧
    w = Unary n ++ cs.flatMap clauseBits

def Sat {n : ℕ} (F : Formula n) : Prop :=
  ∃ x : Fin n → Bool, ∀ k ∈ F,
    (xor (x k.a) k.sa || xor (x k.b) k.sb || xor (x k.c) k.sc) = true

/-- A uniform polynomial-time bitstring function, using finite alphabets
on every stack of the bundled Mathlib Turing machine. -/
def Poly (f : Bits → Bits) : Prop :=
  ∃ t : Turing.TM2ComputableInPolyTime (id : Bits → Bits) (id : Bits → Bits) f,
    ∀ k, Finite (t.tm.Γ k)

def Easy (L : Bits → Prop) : Prop :=
  ∃ f : Bits → Bits, Poly f ∧ ∀ w, (f w = [true] ↔ L w)

def Syntax (C : (n : ℕ) → Set (Formula n)) (w : Bits) : Prop :=
  ∃ n, ∃ F ∈ C n, Encodes F w

def Yes (C : (n : ℕ) → Set (Formula n)) (w : Bits) : Prop :=
  ∃ n, ∃ F ∈ C n, Encodes F w ∧ Sat F

def Window (D n : ℕ) : Set (Formula n) :=
  {F | ∀ k ∈ F, k.c.val - k.a.val ≤ D}

theorem main :
    (∃ C : (n : ℕ) → Set (Formula n),
      Easy (Syntax C) ∧
      (∃ b lo hi : ℝ, 1 < b ∧ 0 < lo ∧ 0 < hi ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀,
        lo * b^n ≤ (Nat.card (C n) : ℝ) ∧ (Nat.card (C n) : ℝ) ≤ hi * b^n) ∧
      ∃ reduce : Bits → Bits, Poly reduce ∧
        (∀ w, Syntax (fun _ => Set.univ) w → Syntax C (reduce w)) ∧
        ∀ w, Yes (fun _ => Set.univ) w ↔ Yes C (reduce w)) ∧
    (∀ D : ℕ, Easy (Yes (Window D))) := by
  sorry

end OMA.S_mo_467220
