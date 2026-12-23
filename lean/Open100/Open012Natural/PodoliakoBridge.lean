import Open100.Open012Natural.Spec
import Open100.Open012Natural.Vendor.Podoliako

namespace Open100.Natural012
open Open100.Open012 Polynomial

/-- Identify the actual tableau enumerator of Podoliako's shape with his real polynomial. -/
theorem podoliako_identity :
    (descentPoly (skew2Row 6 2 7)).map (Int.castRingHom ℝ) = SkewDescent.W := by
  have rot : descentPoly (skew2Row 6 2 7) = descentPoly (skew2Row 7 2 6) := by
    ext k
    rw [coeff_descentPoly_skew2Row _ _ _ _ (by decide),
      coeff_descentPoly_skew2Row _ _ _ _ (by decide)]
    norm_num
    ring
  rw [rot, descentPoly_15_9_7]
  simp [P_15_9_7, SkewDescent.W, map_ofNat]
  ring

theorem podoliako_from_SYT : ¬ RealRooted (descentPoly (skew2Row 6 2 7)) := by
  unfold RealRooted
  rw [podoliako_identity]
  exact SkewDescent.W_not_splits
#print axioms podoliako_from_SYT
end Open100.Natural012
