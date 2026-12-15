import OAI.Combinatorics.EuclideanRamsey.Main
import Adapter

namespace Archive174Main

open Archive174Set

theorem classification (n : ℕ) :
    {A : Set (EuclideanSpace ℝ (Fin n)) | IsRamsey A} = answer n :=
  transfer (fun a hs ha => OAI.EuclideanRamsey.classification_nonempty a hs ha) n

#print axioms classification

end Archive174Main
