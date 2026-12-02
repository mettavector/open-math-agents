import OMAStatements.S_mo_265999

-- Credit: @mettavector. Statement by @romechenko.
namespace CobipartiteCount
open OMA.S_mo_265999
open scoped Classical

variable {a b q : ℕ}
abbrev Edges (a b : ℕ) := Finset (Fin a × Fin b)
abbrev Colors (a b q : ℕ) := Fin a ⊕ Fin b → Fin q

def valid (A : Fin a → Fin b → Bool) (M : Edges a b) : Prop :=
  (∀ e ∈ M, A e.1 e.2 = true) ∧
  ∀ e ∈ M, ∀ f ∈ M, e ≠ f → e.1 ≠ f.1 ∧ e.2 ≠ f.2

def paired (c : Colors a b q) : Edges a b :=
  Finset.univ.filter fun e => c (.inl e.1) = c (.inr e.2)

@[simp] theorem mem_paired (c : Colors a b q) (i : Fin a) (j : Fin b) :
    (i,j) ∈ paired c ↔ c (.inl i) = c (.inr j) := by simp [paired]

theorem valid_paired {A : Fin a → Fin b → Bool} {c : Colors a b q}
    (hc : Proper A c) : valid A (paired c) := by
  constructor
  · rintro ⟨i,j⟩ h
    exact hc.2.2 i j ((mem_paired _ _ _).mp h)
  · rintro ⟨i,j⟩ hij ⟨k,l⟩ hkl hne
    rw [mem_paired] at hij hkl
    constructor
    · intro h
      change i = k at h
      subst k
      exact hne (Prod.ext rfl (hc.2.1 (hij.symm.trans hkl)))
    · intro h
      change j = l at h
      subst l
      exact hne (Prod.ext (hc.1 (hij.trans hkl.symm)) rfl)

/-- A matched right vertex shares the left endpoint as its representative. -/
def hit (M : Edges a b) (j : Fin b) := ∃ i, (i,j) ∈ M
abbrev Reps (M : Edges a b) := Fin a ⊕ {j : Fin b // ¬hit M j}

noncomputable def rightRep (M : Edges a b) (j : Fin b) : Reps M :=
  if h : hit M j then Sum.inl h.choose else Sum.inr ⟨j,h⟩

variable {A : Fin a → Fin b → Bool} {M : Edges a b}

private theorem same_right (hv : valid A M) {i k : Fin a} {j : Fin b}
    (hi : (i,j) ∈ M) (hk : (k,j) ∈ M) : i = k := by
  by_contra h
  exact (hv.2 _ hi _ hk (fun e => h (congrArg Prod.fst e))).2 rfl

private theorem same_left (hv : valid A M) {i : Fin a} {j l : Fin b}
    (hj : (i,j) ∈ M) (hl : (i,l) ∈ M) : j = l := by
  by_contra h
  exact (hv.2 _ hj _ hl (fun e => h (congrArg Prod.snd e))).1 rfl

private theorem inl_right (hv : valid A M) (i : Fin a) (j : Fin b) :
    Sum.inl i = rightRep M j ↔ (i,j) ∈ M := by
  unfold rightRep
  split_ifs with h
  · simp only [Sum.inl.injEq]
    constructor
    · rintro rfl
      exact h.choose_spec
    · intro hi
      exact same_right hv hi h.choose_spec
  · simp only [false_iff]
    exact fun hij => h ⟨i,hij⟩

private theorem right_injective (hv : valid A M) : Function.Injective (rightRep M) := by
  intro j l h
  by_cases hj : hit M j
  · have hj' := (inl_right hv hj.choose j).2 hj.choose_spec
    exact same_left hv hj.choose_spec ((inl_right hv _ l).1 (hj'.trans h))
  · by_cases hl : hit M l
    · have hl' := (inl_right hv hl.choose l).2 hl.choose_spec
      exact (hj ⟨_,(inl_right hv _ j).1 (hl'.trans h.symm)⟩).elim
    · simpa [rightRep,hj,hl] using h

abbrev Fiber (A : Fin a → Fin b → Bool) (M : Edges a b) (q : ℕ) :=
  {c : Colors a b q // Proper A c ∧ paired c = M}

noncomputable def pack (hv : valid A M) (e : Reps M ↪ Fin q) : Fiber A M q := by
  let c : Colors a b q := Sum.elim (fun i => e (.inl i)) (fun j => e (rightRep M j))
  have cross (i : Fin a) (j : Fin b) : c (.inl i) = c (.inr j) ↔ (i,j) ∈ M :=
    e.injective.eq_iff.trans (inl_right hv i j)
  refine ⟨c, ⟨e.injective.comp Sum.inl_injective, e.injective.comp (right_injective hv),
    fun i j h => hv.1 _ ((cross i j).1 h)⟩, ?_⟩
  ext ⟨i,j⟩
  exact (mem_paired c i j).trans (cross i j)

private def unpack (c : Fiber A M q) : Reps M ↪ Fin q where
  toFun := Sum.elim (fun i => c.val (.inl i)) (fun j => c.val (.inr j.val))
  inj' := by
    have no (i : Fin a) (j : {j : Fin b // ¬hit M j}) :
        c.val (.inl i) ≠ c.val (.inr j.val) := by
      intro h
      apply j.property
      exact ⟨i,(congrArg (fun S : Edges a b => (i,j.val) ∈ S) c.property.2).mp
        ((mem_paired _ _ _).2 h)⟩
    rintro (i|j) (k|l) h
    · exact congrArg Sum.inl (c.property.1.1 h)
    · exact (no i l h).elim
    · exact (no k j h.symm).elim
    · exact congrArg Sum.inr (Subtype.ext (c.property.1.2.1 h))

/-- Labeling the representatives injectively is equivalent to coloring with
precisely this set of cross-clique pairs of equal colors. -/
noncomputable def fiberEquiv (hv : valid A M) : (Reps M ↪ Fin q) ≃ Fiber A M q where
  toFun := pack hv
  invFun := unpack
  left_inv e := by
    apply DFunLike.ext
    rintro (i|j)
    · rfl
    · change e (rightRep M j.val) = _
      simp [rightRep,j.property]
  right_inv c := by
    apply Subtype.ext
    funext z
    cases z with
    | inl i => rfl
    | inr j =>
      change unpack c (rightRep M j) = _
      unfold rightRep
      split_ifs with h
      · exact (mem_paired _ _ _).1 (c.property.2.symm ▸ h.choose_spec)
      · rfl



private theorem card_proj (hv : valid A M) :
    (M.image Prod.fst).card = M.card ∧ (M.image Prod.snd).card = M.card := by
  constructor
  · apply Finset.card_image_of_injOn
    intro e he f hf h
    by_contra hn
    exact (hv.2 e he f hf hn).1 h
  · apply Finset.card_image_of_injOn
    intro e he f hf h
    by_contra hn
    exact (hv.2 e he f hf hn).2 h

private theorem card_reps (hv : valid A M) :
    Fintype.card (Reps M) = a + b - M.card := by
  classical
  have hr : Fintype.card {j : Fin b // hit M j} = M.card := by
    rw [← (card_proj hv).2]
    apply Fintype.card_of_subtype
    intro j
    simp only [Finset.mem_image, hit]
    constructor
    · rintro ⟨⟨i,j⟩,h,rfl⟩
      exact ⟨i,h⟩
    · rintro ⟨i,h⟩
      exact ⟨(i,j),h,rfl⟩
  have hb : M.card ≤ b := by
    rw [← (card_proj hv).2]
    simpa using (M.image Prod.snd).card_le_univ
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_subtype_compl, hr, Fintype.card_fin]
  omega

private noncomputable def allMatch (A : Fin a → Fin b → Bool) : Finset (Edges a b) :=
  Finset.univ.filter (valid A)

private theorem expansion (A : Fin a → Fin b → Bool) (q : ℕ) :
    coloringCount A q = ∑ k ∈ Finset.range (min a b + 1),
      matchingCount A k * q.descFactorial (a + b - k) := by
  classical
  let C := Finset.univ.filter (Proper (q := q) A)
  have fiber (M : Edges a b) (hm : M ∈ allMatch A) :
      (C.filter (fun c => paired c = M)).card = q.descFactorial (a+b-M.card) := by
    have hv := (Finset.mem_filter.mp hm).2
    have hc : Fintype.card (Fiber A M q) = (C.filter (fun c => paired c = M)).card := by
      apply Fintype.card_of_subtype
      intro c
      simp [C]
    rw [← hc, ← Fintype.card_congr (fiberEquiv hv), Fintype.card_embedding_eq,
      card_reps hv, Fintype.card_fin]
  have inside (M : Edges a b) (hm : M ∈ allMatch A) : M.card ∈ Finset.range (min a b + 1) := by
    have hp := card_proj (Finset.mem_filter.mp hm).2
    have ha := (M.image Prod.fst).card_le_univ
    have hb := (M.image Prod.snd).card_le_univ
    simp only [Fintype.card_fin, hp.1, hp.2] at ha hb
    simpa using le_min ha hb
  change C.card = _
  rw [Finset.card_eq_sum_card_fiberwise (f := paired) (t := allMatch A)
    (fun c hc => Finset.mem_filter.mpr ⟨Finset.mem_univ _, valid_paired (Finset.mem_filter.mp hc).2⟩)]
  calc
    _ = ∑ M ∈ allMatch A, q.descFactorial (a+b-M.card) := Finset.sum_congr rfl fiber
    _ = ∑ k ∈ Finset.range (min a b+1),
        ∑ M ∈ (allMatch A).filter (fun M => M.card = k), q.descFactorial (a+b-M.card) :=
      (Finset.sum_fiberwise_of_maps_to inside _).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k _
      rw [Finset.sum_const_nat (m := q.descFactorial (a+b-k)) (fun M hm => by
        rw [(Finset.mem_filter.mp hm).2])]
      congr 1
      unfold matchingCount
      congr 1
      ext M
      simp [allMatch, valid, and_comm]


abbrev AllowedPerm {n : ℕ} (A : Fin n → Fin n → Bool) :=
  {σ : Equiv.Perm (Fin n) // ∀ i, A i (σ i) = true}

/-- A balanced coloring is one permutation of the colors on the left and
one allowed perfect matching to the right. -/
private noncomputable def balancedMap {n : ℕ} {A : Fin n → Fin n → Bool}
    (z : Equiv.Perm (Fin n) × AllowedPerm A) :
    {c : Colors n n n // Proper A c} := by
  let c : Colors n n n := Sum.elim z.1 (fun j => z.1 (z.2.val.symm j))
  refine ⟨c,z.1.injective,z.1.injective.comp z.2.val.symm.injective,?_⟩
  intro i j h
  have hij : i = z.2.val.symm j := z.1.injective h
  simpa [hij] using z.2.property i

private theorem balanced (n : ℕ) (A : Fin n → Fin n → Bool) :
    coloringCount A n = n.factorial * permanent A := by
  classical
  have inj : Function.Injective (balancedMap (A := A)) := by
    rintro ⟨e,⟨p,hp⟩⟩ ⟨f,⟨r,hr⟩⟩ h
    have he (i) : e i = f i := congrArg (fun c => c.val (Sum.inl i)) h
    have hef := Equiv.ext he
    subst f
    have hs (j) : p.symm j = r.symm j :=
      e.injective (congrArg (fun c => c.val (Sum.inr j)) h)
    have hpr : p = r := Equiv.symm_bijective.injective (Equiv.ext hs)
    subst r
    rfl
  have surj : Function.Surjective (balancedMap (A := A)) := by
    rintro ⟨c,hc⟩
    let e := Equiv.ofBijective (fun i => c (.inl i)) hc.1.bijective_of_finite
    let r := Equiv.ofBijective (fun j => c (.inr j)) hc.2.1.bijective_of_finite
    let p := e.trans r.symm
    have hp (i) : A i (p i) = true := hc.2.2 i _ (r.apply_symm_apply (e i)).symm
    refine ⟨⟨e,⟨p,hp⟩⟩,Subtype.ext ?_⟩
    funext z
    cases z with
    | inl i => rfl
    | inr j => exact e.apply_symm_apply (r j)
  have h := Fintype.card_congr (Equiv.ofBijective _ ⟨inj,surj⟩)
  rw [Fintype.card_prod, Fintype.card_perm, Fintype.card_fin,
    Fintype.card_subtype, Fintype.card_subtype] at h
  exact h.symm

end CobipartiteCount

theorem OMA.solution : type_of% @OMA.S_mo_265999.main :=
  ⟨fun _ _ q A => CobipartiteCount.expansion A q, CobipartiteCount.balanced⟩
