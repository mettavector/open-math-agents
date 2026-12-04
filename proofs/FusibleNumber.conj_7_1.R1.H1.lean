import OMAReductions.R_FusibleNumber_conj_7_1_R1

/-! The dyadic height perturbations follow Lemmas 2.8 and 2.9 of Erickson, Nivasch
and Xu, “Fusible numbers and Peano Arithmetic”, doi:10.46298/lmcs-18(3:6)2022. -/
open FusibleNumber OMA.R_FusibleNumber_conj_7_1_R1

namespace OMA.FusibleHeight

private abbrev unitAt (n : ℕ) : ℚ := 1 / 2 ^ n
private theorem unitSucc (n : ℕ) : unitAt (n+1) = unitAt n / 2 := inv_two_pow_succ n

private def OnGrid (n : ℕ) (x : ℚ) : Prop := ∃ i : ℤ, x = i * unitAt n

private theorem finer {n m : ℕ} {x : ℚ} (h : OnGrid n x) (hnm : n ≤ m) : OnGrid m x := by
  obtain ⟨i, hi⟩ := h
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
  refine ⟨i * 2 ^ k, ?_⟩
  rw [hi]
  push_cast
  simp only [unitAt, pow_add]
  field_simp

private theorem gridAddOne {n : ℕ} {x : ℚ} (h : OnGrid n x) : OnGrid n (x+1) := by
  obtain ⟨i, rfl⟩ := h
  refine ⟨i + 2 ^ n, ?_⟩
  push_cast
  simp only [unitAt]
  field_simp

private theorem gap {n : ℕ} {a b : ℚ} (ha : OnGrid n a) (hb : OnGrid n b)
    (hlt : a < b) : a + unitAt n ≤ b := by
  obtain ⟨i, rfl⟩ := ha
  obtain ⟨j, rfl⟩ := hb
  have hp := inv_two_pow_pos n
  have hij : i < j := by exact_mod_cast (lt_of_mul_lt_mul_right hlt (le_of_lt hp))
  have hi : (i : ℚ) + 1 ≤ (j : ℚ) := by exact_mod_cast (show i + 1 ≤ j by omega)
  simpa [add_mul] using mul_le_mul_of_nonneg_right hi hp.le

private structure Heights (n : ℕ) (x : ℚ) : Prop where
  grid : OnGrid n x
  atZero : n = 0 → x = 0
  up : IsFusible (x + unitAt (n+1))
  down : 0 < n → IsFusible (x - unitAt n)

private theorem extend {n m : ℕ} {a b : ℚ} (ha : Heights n a) (hb : Heights m b)
    (hn : m ≤ n) (fb : IsFusible b) (h : |a-b| < 1) :
    Heights (n+1) ((a+b+1)/2) := by
  have gb := finer hb.grid hn
  obtain ⟨lo, hi⟩ := abs_lt.mp h
  have hab := gap ha.grid (gridAddOne gb) (show a < b+1 by linarith)
  have hba := gap gb (gridAddOne ha.grid) (show b < a+1 by linarith)
  have hp := inv_two_pow_pos n
  have hstep := inv_two_pow_succ n
  refine ⟨?_, by omega, ?_, ?_⟩
  · obtain ⟨i, hi'⟩ := ha.grid
    obtain ⟨j, hj⟩ := gridAddOne gb
    refine ⟨i+j, ?_⟩
    push_cast
    rw [show a+b+1 = a+(b+1) by ring, hi', hj, unitSucc]
    ring
  · have hvalid : |(a + unitAt (n+1)) - b| < 1 := by
      apply abs_lt.mpr
      constructor <;> dsimp [unitAt] at * <;> linarith
    apply isFusible_of_eq (IsFusible.fuse _ _ ha.up fb hvalid)
    rw [unitSucc (n+1)]
    ring
  · intro _
    by_cases hz : n = 0
    · have a0 := ha.atZero hz
      have b0 := hb.atZero (by omega)
      rw [hz, a0, b0]
      convert IsFusible.zero using 1 <;> norm_num [unitAt]
    · by_cases lt' : b < a - unitAt n + 1
      · have hvalid : |(a-unitAt n)-b| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
        apply isFusible_of_eq (IsFusible.fuse _ _ (ha.down (by omega)) fb hvalid)
        dsimp [unitAt] at *
        linarith
      · apply isFusible_of_eq fb
        dsimp [unitAt] at *
        linarith

private theorem heights {x : ℚ} (fx : IsFusible x) : ∃ n, Heights n x := by
  induction fx with
  | zero =>
    refine ⟨0, ⟨⟨0, by simp⟩, fun _ => rfl, ?_, by omega⟩⟩
    convert FusibleNumber.isFusible_one_half using 1 <;> norm_num [unitAt]
  | fuse a b fa fb h ia ib =>
    obtain ⟨n, hn⟩ := ia
    obtain ⟨m, hm⟩ := ib
    rcases le_total m n with hmn | hnm
    · exact ⟨_, extend hn hm hmn fb h⟩
    · have h' : |b-a| < 1 := by rwa [abs_sub_comm]
      exact ⟨m+1, by simpa only [add_comm b a] using extend hm hn hnm fa h'⟩

private theorem ladder {x : ℚ} (fx : IsFusible x) (k : ℕ) :
    IsFusible (x+1-unitAt k) := by
  induction k with
  | zero => simpa [unitAt] using fx
  | succ k ih =>
    have hp := inv_two_pow_pos k
    have hl := inv_two_pow_le_one k
    have h : |x-(x+1-unitAt k)| < 1 := abs_lt.mpr ⟨by dsimp [unitAt]; linarith,
      by dsimp [unitAt]; linarith⟩
    apply isFusible_of_eq (IsFusible.fuse _ _ fx ih h)
    rw [unitSucc]
    ring

theorem endpoint : H1 := by
  intro x y _ hxy fx fy between
  obtain ⟨a, ha⟩ := heights fx
  obtain ⟨b, hb⟩ := heights fy
  have hab : a < b := by
    by_contra! h
    have bound := gap ha.grid (finer hb.grid h) hxy
    have hp := inv_two_pow_pos a
    apply between _ ha.up
    rw [Set.mem_Ioo]
    dsimp [unitAt] at *
    rw [inv_two_pow_succ]
    constructor <;> linarith
  have bound := gap (finer ha.grid hab.le) hb.grid hxy
  have hp := inv_two_pow_pos b
  have eq : x = y-unitAt b := by
    by_contra h
    apply between _ (hb.down (by omega))
    exact ⟨lt_of_le_of_ne (by linarith) h, by dsimp [unitAt]; linarith⟩
  apply isFusible_of_eq (ladder fx b)
  linarith

end OMA.FusibleHeight

theorem OMA.solution : OMA.R_FusibleNumber_conj_7_1_R1.H1 := OMA.FusibleHeight.endpoint
