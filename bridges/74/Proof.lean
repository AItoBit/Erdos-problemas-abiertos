/- External disproof by preternatural-tocsin. The workflow pins its source by commit and SHA-256. -/
import FormalConjectures.RecheckSpec
import FormalConjectures.External74

namespace Archive74

universe u

theorem refutation : ¬ Frozen74.Target.{u} := OMA.disproof

#print axioms refutation

end Archive74
