import OMAStatements.S_oeis_a056158

-- Substitute the defining recurrence and collect the resulting integer terms.
theorem OMA.solution : type_of% @OMA.S_oeis_a056158.main := by
  grind [OMA.S_oeis_a056158.fromThree]
