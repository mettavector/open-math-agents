import OMAStatements.S_mo_337798

-- Credit: @mettavector

namespace GrassmannianShift

variable {K U V : Type*} [Field K] [AddCommGroup U] [Module K U]
  [AddCommGroup V] [Module K V]

/-- In an injective frame, a symmetry fixes the image exactly when it has
a unique invertible matrix on the space of frame coordinates. -/
theorem fixed_range_iff_unique (i : U →ₗ[K] V) (hi : Function.Injective i)
    (T : V ≃ₗ[K] V) :
    i.range.map T.toLinearMap = i.range ↔
      ∃! B : U ≃ₗ[K] U, ∀ x, T (i x) = i (B x) := by
  constructor
  · intro h
    let e := LinearEquiv.ofInjective i hi
    let r := (T.submoduleMap i.range).trans (LinearEquiv.ofEq _ _ h)
    let B := (e.trans r).trans e.symm
    have hB (x : U) : T (i x) = i (B x) := by
      change T (i x) = i (e.symm (r (e x)))
      rw [LinearEquiv.ofInjective_symm_apply]
      rfl
    exact ⟨B, hB, fun C hC => LinearEquiv.ext fun x => hi ((hC x).symm.trans (hB x))⟩
  · rintro ⟨B, hB, _⟩
    ext y
    constructor
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨B x, (hB x).symm⟩
    · rintro ⟨x, rfl⟩
      refine ⟨i (B.symm x), ⟨_, rfl⟩, ?_⟩
      exact (hB _).trans (congrArg i (B.apply_symm_apply x))

/-- Fixed subspaces isomorphic to the chosen coordinate space U. -/
abbrev FixedPlanes (K U V : Type*) [Field K] [AddCommGroup U] [Module K U]
    [AddCommGroup V] [Module K V] (T : V ≃ₗ[K] V) :=
  {W : Submodule K V // W.map T.toLinearMap = W ∧ Nonempty (U ≃ₗ[K] W)}

/-- Full-rank frames whose images are fixed. -/
abbrev FixedFrames (K U V : Type*) [Field K] [AddCommGroup U] [Module K U]
    [AddCommGroup V] [Module K V] (T : V ≃ₗ[K] V) :=
  {i : U →ₗ[K] V // Function.Injective i ∧ i.range.map T.toLinearMap = i.range}

/-- Counting frames weights each fixed plane by exactly the order of GL(U). -/
theorem count_fixed_frames (T : V ≃ₗ[K] V) :
    Nat.card (FixedFrames K U V T) =
      Nat.card (FixedPlanes K U V T) * Nat.card (U ≃ₗ[K] U) := by
  classical
  let basis (W : FixedPlanes K U V T) : U ≃ₗ[K] W.val := W.property.2.some
  let frame (W : FixedPlanes K U V T) (g : U ≃ₗ[K] U) :=
    W.val.subtype.comp (g.trans (basis W)).toLinearMap
  have image (W : FixedPlanes K U V T) (g : U ≃ₗ[K] U) : (frame W g).range = W.val := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ((g.trans (basis W)) x).property
    · intro hy
      refine ⟨(g.trans (basis W)).symm ⟨y, hy⟩, ?_⟩
      exact congrArg Subtype.val ((g.trans (basis W)).apply_symm_apply ⟨y, hy⟩)
  let enum (z : FixedPlanes K U V T × (U ≃ₗ[K] U)) : FixedFrames K U V T :=
    ⟨frame z.1 z.2, Subtype.val_injective.comp (z.2.trans (basis z.1)).injective,
      by rw [image]; exact z.1.property.1⟩
  have inj : Function.Injective enum := by
    rintro ⟨W, g⟩ ⟨W', g'⟩ h
    have hm : frame W g = frame W' g' := congrArg Subtype.val h
    have hW : W = W' := Subtype.ext ((image W g).symm.trans
      ((congrArg LinearMap.range hm).trans (image W' g')))
    subst W'
    congr 1
    ext x
    apply (basis W).injective
    apply Subtype.ext
    exact LinearMap.congr_fun hm x
  have surj : Function.Surjective enum := by
    rintro ⟨i, hi, hT⟩
    let e := LinearEquiv.ofInjective i hi
    let W : FixedPlanes K U V T := ⟨i.range, hT, ⟨e⟩⟩
    refine ⟨(W, e.trans (basis W).symm), Subtype.ext ?_⟩
    apply LinearMap.ext
    intro x
    change ((basis W) ((basis W).symm (e x)) : V) = i x
    rw [LinearEquiv.apply_symm_apply]
    rfl
  exact (Nat.card_congr (Equiv.ofBijective enum ⟨inj, surj⟩).symm).trans (Nat.card_prod _ _)

/-- The numerator can be enumerated using linear maps and matrices on U alone:
the unique intertwining automorphism records the action on the chosen frame. -/
theorem count_intertwiners (T : V ≃ₗ[K] V) :
    Nat.card {z : (U →ₗ[K] V) × (U ≃ₗ[K] U) //
        Function.Injective z.1 ∧ ∀ x, T (z.1 x) = z.1 (z.2 x)} =
      Nat.card (FixedPlanes K U V T) * Nat.card (U ≃ₗ[K] U) := by
  let forget (z : {z : (U →ₗ[K] V) × (U ≃ₗ[K] U) //
      Function.Injective z.1 ∧ ∀ x, T (z.1 x) = z.1 (z.2 x)}) : FixedFrames K U V T :=
    ⟨z.val.1, z.property.1, (fixed_range_iff_unique _ z.property.1 T).2
      ⟨z.val.2, z.property.2, fun B hB => LinearEquiv.ext fun x =>
        z.property.1 ((hB x).symm.trans (z.property.2 x))⟩⟩
  have inj : Function.Injective forget := by
    rintro ⟨⟨i, A⟩, hi, hA⟩ ⟨⟨j, B⟩, _, hB⟩ h
    have hij : i = j := congrArg Subtype.val h
    subst j
    apply Subtype.ext
    exact Prod.ext rfl (LinearEquiv.ext fun x => hi ((hA x).symm.trans (hB x)))
  have surj : Function.Surjective forget := by
    rintro ⟨i, hi, h⟩
    obtain ⟨B, hB, _⟩ := (fixed_range_iff_unique _ hi T).1 h
    exact ⟨⟨(i, B), hi, hB⟩, rfl⟩
  exact (Nat.card_congr (Equiv.ofBijective forget ⟨inj, surj⟩)).trans (count_fixed_frames T)


open OMA.S_mo_337798

private theorem expand_rows {d L : ℕ} (u : Kˣ) (B : U ≃ₗ[K] U)
    (i : U →ₗ[K] (Fin d → Fin (L+1) → K))
    (hi : ∀ x, shift K d L u (i x) = i (B x)) (r : Fin d) (j : Fin (L+1)) (x : U) :
    i x r j = i ((B ^ (j : ℕ)) x) r 0 := by
  induction j using Fin.induction generalizing x with
  | zero => simp
  | succ j ih =>
    have step := congrFun (congrFun (hi x) r) j.castSucc
    simp [shift, Fin.tail] at step
    calc
      i x r j.succ = i (B x) r j.castSucc := step
      _ = i ((B ^ (j : ℕ)) (B x)) r 0 := ih (B x)
      _ = _ := by simp [pow_succ]

private theorem compressed_count {d L : ℕ} (u : Kˣ) :
    Nat.card (FixedPlanes K U (Fin d → Fin (L+1) → K) (shift K d L u)) *
      Nat.card (U ≃ₗ[K] U) =
    Nat.card {z : (U ≃ₗ[K] U) × (Fin d → U →ₗ[K] K) //
      Function.Injective (frame L z.1 z.2) ∧
      ∀ r x, z.2 r ((z.1 ^ (L+1)) x) = (u : K) * z.2 r x} := by
  rw [← count_intertwiners]
  let expand (z : {z : (U ≃ₗ[K] U) × (Fin d → U →ₗ[K] K) //
      Function.Injective (frame L z.1 z.2) ∧
      ∀ r x, z.2 r ((z.1 ^ (L+1)) x) = (u : K) * z.2 r x}) :
      {w : (U →ₗ[K] (Fin d → Fin (L+1) → K)) × (U ≃ₗ[K] U) //
        Function.Injective w.1 ∧ ∀ x, shift K d L u (w.1 x) = w.1 (w.2 x)} := by
    refine ⟨(frame L z.val.1 z.val.2, z.val.1), z.property.1, ?_⟩
    intro x
    funext r j
    refine Fin.lastCases ?_ (fun t => ?_) j
    · simpa [shift, frame, pow_succ] using (z.property.2 r x).symm
    · simp [shift, frame, Fin.tail, pow_succ]
  have inj : Function.Injective expand := by
    rintro ⟨⟨B,v⟩,hv⟩ ⟨⟨C,w⟩,hw⟩ h
    have hc : B = C := congrArg (fun z => z.val.2) h
    have hf : frame L B v = frame L C w := congrArg (fun z => z.val.1) h
    subst C
    apply Subtype.ext
    refine Prod.ext rfl ?_
    funext r
    ext x
    simpa [frame] using congrArg (fun i : U →ₗ[K] (Fin d → Fin (L+1) → K) => i x r 0) hf
  have surj : Function.Surjective expand := by
    rintro ⟨⟨i,B⟩, hinj, hi⟩
    let v (r : Fin d) : U →ₗ[K] K := (LinearMap.proj 0).comp ((LinearMap.proj r).comp i)
    have hf : frame L B v = i := by
      apply LinearMap.ext
      intro x
      funext r j
      exact (expand_rows u B i hi r j x).symm
    have wrap (r : Fin d) (x : U) : v r ((B ^ (L+1)) x) = (u : K) * v r x := by
      have last := congrFun (congrFun (hi x) r) (Fin.last L)
      simp [shift] at last
      have e := expand_rows u B i hi r (Fin.last L) (B x)
      simpa [v, pow_succ] using e.symm.trans last.symm
    refine ⟨⟨(B,v), hf ▸ hinj, wrap⟩, Subtype.ext (Prod.ext hf rfl)⟩
  exact Nat.card_congr (Equiv.ofBijective expand ⟨inj, surj⟩).symm

end GrassmannianShift

/-! Identification of the ordinary Grassmannian shift's divisor powers
with the interleaved linear map used in the submitted formula. -/

namespace GrassmannianShift

/-- Move the first entry to the end, applying g at the wrap. -/
def rotateRow {A : Type*} {m : ℕ} (g : A → A) (v : Fin (m+1) → A) : Fin (m+1) → A :=
  Fin.snoc (Fin.tail v) (g (v 0))

private theorem read_iterate {A : Type*} {m : ℕ} (g : A → A) (i : Fin (m+1)) :
    ∀ v : Fin (m+1) → A, ((rotateRow g)^[i.val] v) 0 = v i := by
  induction i using Fin.induction with
  | zero => intro v; rfl
  | succ i ih =>
    intro v
    change ((rotateRow g)^[i.val+1] v) 0 = v i.succ
    rw [Function.iterate_succ_apply]
    exact (ih (rotateRow g v)).trans (by simp [rotateRow, Fin.tail])

theorem rotate_full_turn {A : Type*} {m : ℕ} (g : A → A) (v : Fin (m+1) → A) :
    (rotateRow g)^[m+1] v = fun i => g (v i) := by
  have hz (w : Fin (m+1) → A) : ((rotateRow g)^[m+1] w) 0 = g (w 0) := by
    rw [Function.iterate_succ_apply]
    change ((rotateRow g)^[(Fin.last m).val] (rotateRow g w)) 0 = _
    rw [read_iterate]
    simp [rotateRow]
  funext i
  rw [← read_iterate g i ((rotateRow g)^[m+1] v),
    ← Function.iterate_add_apply, Nat.add_comm (i : ℕ) (m+1), Function.iterate_add_apply, hz, read_iterate]

/-- Under the coordinate ordering j*(m+1)+r, advance r first, then j.
The inner wrap multiplies by u when both coordinates wrap. -/
def interleavedStep {K : Type*} [Field K] (m L : ℕ) (u : Kˣ) :
    (Fin (m+1) → Fin (L+1) → K) → (Fin (m+1) → Fin (L+1) → K) :=
  rotateRow (rotateRow (fun a => (u : K) * a))

theorem divisor_power_eq_board_shift {K : Type*} [Field K] (m L : ℕ) (u : Kˣ)
    (v : Fin (m+1) → Fin (L+1) → K) :
    (interleavedStep m L u)^[m+1] v = OMA.S_mo_337798.shift K (m+1) L u v :=
  rotate_full_turn _ v

theorem ambient_power_is_scalar {K : Type*} [Field K] (m L : ℕ) (u : Kˣ)
    (v : Fin (m+1) → Fin (L+1) → K) :
    (interleavedStep m L u)^[(m+1)*(L+1)] v = (u : K) • v := by
  rw [Function.iterate_mul]
  have h (s : ℕ) : ∀ w : Fin (m+1) → Fin (L+1) → K,
      ((interleavedStep m L u)^[m+1])^[s] w =
        fun r => (rotateRow (fun a => (u : K) * a))^[s] (w r) := by
    induction s with
    | zero => intro w; rfl
    | succ s ih =>
      intro w
      rw [Function.iterate_succ_apply, ih]
      funext r
      rw [divisor_power_eq_board_shift, Function.iterate_succ_apply]
      rfl
  rw [h]
  funext r
  exact rotate_full_turn _ _

end GrassmannianShift

/-! Divisor inversion for the orbit multiplicities in the Grassmannian shift
problem. This part only uses the finite self-map induced on the planes. -/

open Function
open scoped BigOperators Classical

namespace GrassmannianShift

variable {α : Type*} [Fintype α] (f : α → α)

noncomputable def periodicPointsAt (d : ℕ) : Finset α := by
  classical exact Finset.univ.filter (IsPeriodicPt f d)

noncomputable def leastPeriodPoints (d : ℕ) : Finset α := by
  classical exact Finset.univ.filter (fun x => minimalPeriod f x = d)

/-- Cyclic lists identify all choices of the first point of the same orbit. -/
noncomputable def orbitsOfLength (d : ℕ) : Finset (Cycle α) := by
  classical exact (leastPeriodPoints f d).image (periodicOrbit f)

private theorem orbit_fiber_card {d : ℕ} (hd : 0 < d) {x : α}
    (hx : minimalPeriod f x = d) :
    ((leastPeriodPoints f d).filter (fun y => periodicOrbit f y = periodicOrbit f x)).card = d := by
  classical
  have hp : x ∈ periodicPts f := minimalPeriod_pos_iff_mem_periodicPts.mp (hx ▸ hd)
  let points := (List.range (minimalPeriod f x)).map fun n => f^[n] x
  have hcycle : (points : Cycle α) = periodicOrbit f x := rfl
  have heq : (leastPeriodPoints f d).filter (fun y => periodicOrbit f y = periodicOrbit f x)
      = points.toFinset := by
    ext y
    simp only [leastPeriodPoints, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset]
    rw [← Cycle.mem_coe_iff, hcycle]
    constructor
    · rintro ⟨hy, hxy⟩
      rw [← hxy]
      exact self_mem_periodicOrbit (minimalPeriod_pos_iff_mem_periodicPts.mp (hy ▸ hd))
    · intro hy
      obtain ⟨n, rfl⟩ := (mem_periodicOrbit_iff hp).mp hy
      exact ⟨(minimalPeriod_apply_iterate hp n).trans hx, periodicOrbit_apply_iterate_eq hp n⟩
  have hnodup : points.Nodup := Cycle.nodup_coe_iff.mp (hcycle ▸ nodup_periodicOrbit)
  rw [heq, List.toFinset_card_of_nodup hnodup]
  simpa [points] using hx

theorem orbit_count_inversion {d : ℕ} (hd : 0 < d) :
    ∑ p ∈ d.divisorsAntidiagonal,
        ArithmeticFunction.moebius p.1 * ((periodicPointsAt f p.2).card : ℤ) =
      (orbitsOfLength f d).card * (d : ℤ) := by
  classical
  have hsum (n : ℕ) (hn : 0 < n) :
      ∑ i ∈ n.divisors, ((leastPeriodPoints f i).card : ℤ) =
        ((periodicPointsAt f n).card : ℤ) := by
    exact_mod_cast (by
      simpa [leastPeriodPoints, periodicPointsAt, Nat.mem_divisors, hn.ne',
        isPeriodicPt_iff_minimalPeriod_dvd] using
        Finset.sum_card_fiberwise_eq_card_filter (Finset.univ : Finset α) n.divisors
          (minimalPeriod f) :
      ∑ i ∈ n.divisors, (leastPeriodPoints f i).card = (periodicPointsAt f n).card)
  have hinv := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq.mp hsum) d hd
  simp only [Int.cast_id] at hinv
  rw [hinv]
  exact_mod_cast (by
    rw [Finset.card_eq_sum_card_fiberwise (f := periodicOrbit f)
      (t := orbitsOfLength f d) (fun _ h => Finset.mem_image_of_mem _ h)]
    apply Finset.sum_const_nat
    intro c hc
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hc
    exact orbit_fiber_card f hd (Finset.mem_filter.mp hx).2 :
    (leastPeriodPoints f d).card = (orbitsOfLength f d).card * d)

end GrassmannianShift

namespace GrassmannianShift

variable {K U V : Type*} [Field K] [AddCommGroup U] [Module K U]
  [AddCommGroup V] [Module K V]

abbrev Planes (K U V : Type*) [Field K] [AddCommGroup U] [Module K U]
    [AddCommGroup V] [Module K V] :=
  {W : Submodule K V // Nonempty (U ≃ₗ[K] W)}

/-- Apply the ambient automorphism to a plane of the specified dimension. -/
def planeStep (T : V ≃ₗ[K] V) (W : Planes K U V) : Planes K U V :=
  ⟨W.val.map T.toLinearMap, W.property.map (fun b => b.trans (T.submoduleMap W.val))⟩

private theorem planeStep_iterate (T : V ≃ₗ[K] V) (s : ℕ) (W : Planes K U V) :
    ((planeStep T)^[s] W).val = W.val.map (T ^ s).toLinearMap := by
  induction s generalizing W with
  | zero => simp
  | succ s ih =>
    rw [Function.iterate_succ_apply, ih]
    change (W.val.map T.toLinearMap).map _ = _
    rw [← Submodule.map_comp, pow_succ]
    rfl

private theorem periodic_plane_card (T : V ≃ₗ[K] V) [Fintype (Planes K U V)] (s : ℕ) :
    (periodicPointsAt (planeStep (U := U) T) s).card = Nat.card (FixedPlanes K U V (T^s)) := by
  classical
  let e : {W : Planes K U V // Function.IsPeriodicPt (planeStep T) s W}
      ≃ FixedPlanes K U V (T^s) := {
    toFun := fun W => ⟨W.val.val, (planeStep_iterate T s W.val).symm.trans
      (congrArg Subtype.val W.property), W.val.property⟩
    invFun := fun W => ⟨⟨W.val, W.property.2⟩, Subtype.ext
      ((planeStep_iterate T s ⟨W.val, W.property.2⟩).trans W.property.1)⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype]
  congr 1
  ext w
  simp [periodicPointsAt]

/-- Counts actual length-d orbits of the induced action, using only frames
and automorphisms on the model space to evaluate the sum. -/
theorem plane_orbit_distribution (T : V ≃ₗ[K] V) [Fintype (Planes K U V)]
    [Finite (U ≃ₗ[K] U)] {d : ℕ} (hd : 0 < d) :
    ∑ p ∈ d.divisorsAntidiagonal, ArithmeticFunction.moebius p.1 *
      (Nat.card {z : (U →ₗ[K] V) × (U ≃ₗ[K] U) //
        Function.Injective z.1 ∧ ∀ x, (T ^ p.2) (z.1 x) = z.1 (z.2 x)} : ℤ) =
      (orbitsOfLength (planeStep (U := U) T) d).card * (d : ℤ) *
        Nat.card (U ≃ₗ[K] U) := by
  classical
  simp_rw [count_intertwiners, Nat.cast_mul, ← periodic_plane_card, ← mul_assoc]
  rw [← Finset.sum_mul, orbit_count_inversion _ hd]

end GrassmannianShift

theorem OMA.solution : type_of% @OMA.S_mo_337798.main := by
  intro K _ _ d L k
  exact GrassmannianShift.compressed_count (U := Fin k → K) ((-1 : Kˣ) ^ (k-1))
