import AlmanacDefs
import ArdicWord

namespace AlmanacSubmission

/-- Every superpermutation on fifteen symbols has length at least 1401154861315. -/
theorem lower_fifteen : ∀ w : Almanac.Word 15, Almanac.IsSuperpermutation 15 w → 1401154861315 ≤ w.length := Ardic.Word.lower_fifteen

end AlmanacSubmission
