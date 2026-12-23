import Open100.Open012Natural.Spec
namespace Open100.Natural012
open Open100.Open012

def F (p q a k : ℕ) : ℤ :=
  ((words p q).filter fun w ↦ isValidAux a w = true ∧ listDes (w.map Bool.not) = k).card

def gap (p q b k : ℕ) : Prop :=
  count p q b k ^ 2 * (k : ℤ) * ((p-k : ℕ) : ℤ) >
  count p q b (k-1) * count p q b (k+1) * ((k+1 : ℕ) : ℤ) * ((p-k+1 : ℕ) : ℤ)
end Open100.Natural012
