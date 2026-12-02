import OMAStatements.S_mo_435993

-- Credit: @mettavector

theorem OMA.solution : type_of% @OMA.S_mo_435993.main := by
  intro K _ _ a b x ha
  rw [add_eq_zero_iff_eq_neg, CharTwo.neg_eq]
  field_simp [ha]
