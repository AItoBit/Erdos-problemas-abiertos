import Mathlib

/-!
# Integer certificates for Erdős 217

For g = 0 or 1, use a lattice with basis of unit vectors at angle 90 or
60 degrees. These checks are in lattice coordinates. The passage to
Euclidean configurations is explained in the accompanying research note.
-/

namespace Erdos217Lattice

abbrev Point := ℤ × ℤ

def sq (g : ℤ) (p : Point) : ℤ :=
  p.1 * p.1 + g * p.1 * p.2 + p.2 * p.2

def sep (g : ℤ) (p q : Point) : ℤ :=
  sq g (p.1 - q.1, p.2 - q.2)

def area (p q r : Point) : ℤ :=
  (q.1 - p.1) * (r.2 - p.2) - (q.2 - p.2) * (r.1 - p.1)

def circleDet (g : ℤ) (p q r s : Point) : ℤ :=
  (sq g s - sq g p) * area p q r - (sq g r - sq g p) * area p q s +
  (sq g q - sq g p) * area p r s

/-- Test each element together with exactly the elements that follow it. -/
def eachTail (f : Point → List Point → Bool) : List Point → Bool
  | [] => true
  | p :: ps => f p ps && eachTail f ps

def general (g : ℤ) (ps : List Point) : Bool :=
  eachTail (fun p qs =>
    eachTail (fun q rs =>
      eachTail (fun r ss =>
        area p q r != 0 && ss.all (fun s => circleDet g p q r s != 0)) rs) qs) ps

def distances (g : ℤ) : List Point → List ℤ
  | [] => []
  | p :: ps => ps.map (sep g p) ++ distances g ps

def check (n : ℕ) (g : ℤ) (ps : List Point) : Bool :=
  let ds := distances g ps
  let values := ds.eraseDups
  (g == 0 || g == 1) && ps.length == n && ds.all (fun d => decide (0 < d)) &&
    general g ps && values.length == n - 1 &&
    (List.range (n - 1)).all (fun i => values.any (fun d => ds.count d == i + 1))

set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

theorem certificate1 : check 1 0
    [(0,0)] = true := by
  decide +kernel

theorem certificate2 : check 2 0
    [(0,0), (1,0)] = true := by
  decide +kernel

theorem certificate3 : check 3 0
    [(0,0), (1,1), (0,1)] = true := by
  decide +kernel

theorem certificate4 : check 4 0
    [(0,0), (2,1), (1,1), (1,0)] = true := by
  decide +kernel

theorem certificate5 : check 5 1
    [(0,0), (2,1), (-1,2), (-1,3), (0,1)] = true := by
  decide +kernel

theorem certificate6 : check 6 0
    [(0,0), (3,2), (1,1), (1,2), (2,0), (2,1)] = true := by
  decide +kernel

theorem certificate7 : check 7 1
    [(0,0), (3,1), (-1,4), (0,1), (-1,2), (1,3), (2,0)] = true := by
  decide +kernel

theorem certificate8 : check 8 1
    [(0,0), (4,1), (-1,3), (2,1), (1,3), (0,2), (4,-1), (3,-2)] = true := by
  decide +kernel

#print axioms certificate1
#print axioms certificate2
#print axioms certificate3
#print axioms certificate4
#print axioms certificate5
#print axioms certificate6
#print axioms certificate7
#print axioms certificate8

end Erdos217Lattice
