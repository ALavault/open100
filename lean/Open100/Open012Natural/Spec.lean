import Open100.Open012Ext

/-! Natural descents, Alexandersson arXiv:2612.34774v1, Prop. 2.1 (3).
The strict conclusion is a strengthening, not an attribution to that proposition. -/
namespace Open100.Natural012
open Open100.Open012 Open100.Open012Ext Polynomial

def rises {s : SkewShape} (T : SYT s) : ℕ :=
  ((Finset.range (s.size - 1)).filter fun i ↦
    if h : i + 1 < s.size then (T.pos ⟨i + 1, h⟩).1 < (T.pos ⟨i, by omega⟩).1 else False).card

noncomputable def N (s : SkewShape) : Polynomial ℤ :=
  ∑ T : SYT s, X ^ rises T

/-- Row lengths p,q and overlap b. The term at zero has no reflected paths. -/
def count (p q b k : ℕ) : ℤ :=
  (p.choose k : ℤ) * q.choose k -
    if k = 0 then 0 else
      ((p + q - b - 1).choose (k - 1) : ℤ) * (b + 1).choose (k + 1)

def Formula : Prop :=
  ∀ a b c k : ℕ, (N (skew2Row a b c)).coeff k = count (a+b) (b+c) b k

def Target : Prop :=
  ∀ a b c : ℕ,
    let P := N (skew2Row a b c)
    P.natDegree = (if a = 0 ∧ c = 0 then b - 1 else min (a+b) (b+c)) ∧
    StrictULC P P.natDegree
end Open100.Natural012
