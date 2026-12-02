import OMAStatements.S_mo_435993

-- Credit: @mettavector

theorem OMA.solution : type_of% @OMA.S_mo_435993.main := by
  classical
  intro p _ h a b c
  dsimp only
  let B : Module.Basis (Fin p.natDegree) (ZMod 2) (AdjoinRoot p) := (AdjoinRoot.powerBasis' h).basis
  have htwo : (2 : AdjoinRoot p) = 0 := by
    simpa only [map_ofNat, map_zero] using
      congrArg (algebraMap (ZMod 2) (AdjoinRoot p)) (show (2 : ZMod 2) = 0 by decide)
  let T : AdjoinRoot p →ₗ[ZMod 2] AdjoinRoot p :=
    { toFun := fun y => a * y ^ 2 + b * y
      map_add' := by intro u v; rw [add_sq, htwo]; ring
      map_smul' := by
        intro r y
        have hr : r = 0 ∨ r = 1 := by decide +revert
        rcases hr with rfl | rfl <;> simp }
  have hM : (fun (i j : Fin p.natDegree) =>
      (AdjoinRoot.modByMonicHom h (a * AdjoinRoot.root p ^ (2 * (j : ℕ)) +
        b * AdjoinRoot.root p ^ (j : ℕ))).coeff i) = LinearMap.toMatrix B B T := by
    funext i j
    rw [LinearMap.toMatrix_apply B B T i j]
    have hBj : B j = AdjoinRoot.root p ^ (j : ℕ) :=
      (AdjoinRoot.powerBasis' h).basis_eq_pow j
    have hT : T (B j) = a * AdjoinRoot.root p ^ (2 * (j : ℕ)) +
        b * AdjoinRoot.root p ^ (j : ℕ) := by
      change a * (B j) ^ 2 + b * B j = _
      rw [hBj, ← pow_mul, Nat.mul_comm (j : ℕ) 2]
    rw [hT]
    exact (AdjoinRoot.powerBasisAux'_repr_apply_to_fun h _ i).symm
  intro x
  rw [hM]
  change T x = c ↔ (LinearMap.toMatrix B B T).mulVec (B.repr x) = ⇑(B.repr c)
  rw [LinearMap.toMatrix_mulVec_repr B B T x]
  exact ⟨fun hx => congrArg (fun y => ⇑(B.repr y)) hx,
    fun hx => B.repr.injective (DFunLike.coe_injective hx)⟩
