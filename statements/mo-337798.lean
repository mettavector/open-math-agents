import Mathlib

/-!
# Orbits of the twisted cyclic shift on a finite Grassmannian

Source: https://mathoverflow.net/questions/337798 (Sam Hopkins).
Credit: @mettavector

For positive ambient dimension n and any divisor d of n write n = d*(L+1).
Index the original coordinates by j*d+r. In these coordinates the d-th power
of the shift acts by one left shift in each of d rows, multiplying the wrapped
coordinate by (-1)^(k-1). The theorem gives its fixed k-plane count by finite
enumeration of d covectors and a k-dimensional change of basis. One divides
the count by |GL_k|. All orbit lengths divide n because the n-th power is
scalar. Hence the fixed counts for its divisors determine the entire orbit
distribution by divisor inversion. This is the fixed-count formulation of
the orbit question.
-/

namespace OMA.S_mo_337798

/-- The d-th power of the signed shift, in interleaved coordinates. -/
def shift (K : Type*) [Field K] (d L : ℕ) (u : Kˣ) :
    (Fin d → Fin (L+1) → K) ≃ₗ[K] (Fin d → Fin (L+1) → K) where
  toFun v r := Fin.snoc (Fin.tail (v r)) ((u : K) * v r 0)
  invFun v r := Fin.cons ((↑u⁻¹ : K) * v r (Fin.last L)) (Fin.init (v r))
  left_inv v := by
    funext r j
    refine Fin.cases ?_ (fun i => ?_) j <;> simp [Fin.tail]
  right_inv v := by
    funext r j
    refine Fin.lastCases ?_ (fun i => ?_) j <;> simp [Fin.init]
  map_add' v w := by
    funext r j
    refine Fin.lastCases ?_ (fun i => ?_) j <;> simp [Fin.tail, mul_add]
  map_smul' a v := by
    funext r j
    refine Fin.lastCases ?_ (fun i => ?_) j <;> simp [Fin.tail, mul_left_comm]

/-- Reconstruct all rows of the frame from their first rows and B. -/
def frame {K U : Type*} [Field K] [AddCommGroup U] [Module K U] {d : ℕ}
    (L : ℕ) (B : U ≃ₗ[K] U) (v : Fin d → U →ₗ[K] K) :
    U →ₗ[K] (Fin d → Fin (L+1) → K) :=
  LinearMap.pi fun r => LinearMap.pi fun j => (v r).comp ((B ^ (j : ℕ)).toLinearMap)

theorem main : ∀ (K : Type) [Field K] [Fintype K] (d L k : ℕ),
    let U := Fin k → K
    let V := Fin d → Fin (L+1) → K
    let u := (-1 : Kˣ) ^ (k-1)
    let S := shift K d L u
    Nat.card {W : Submodule K V // W.map S.toLinearMap = W ∧ Nonempty (U ≃ₗ[K] W)} *
      Nat.card (U ≃ₗ[K] U) =
    Nat.card {z : (U ≃ₗ[K] U) × (Fin d → U →ₗ[K] K) //
      Function.Injective (frame L z.1 z.2) ∧
      ∀ r x, z.2 r ((z.1 ^ (L+1)) x) = (u : K) * z.2 r x} := by
  sorry

end OMA.S_mo_337798
