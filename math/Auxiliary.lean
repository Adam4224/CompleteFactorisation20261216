module

public import Lean

@[expose] public section

/-!
Astra 6.2. A certificate for the actual source and 19 internal auxiliary boxes.
Units are 10^-12 times H. Each pair is (width, child). The parent is determined
by its predecessor. All inequalities are checked by Lean's kernel.
-/
namespace OneNorm.Auxiliary

def scale : Nat := 10^12
def degreeScale : Nat := 1442250000000
def base : Nat := 961499700000
def budget : Nat := 961500500000

def boxes : List (Nat × Nat) := [
    (768961159336039, 512960818171077),
    (256961159336039, 171627787225452),
    (86294643863226, 57850211039389),
    (29405855770195, 19924385909277),
    (10442943205139, 7282455398754),
    (4121977949877, 3068482295081),
    (2014991398041, 1663825838246),
    (1312663169623, 1195607434096),
    (1078553967548, 1039534770978),
    (1000517635989, 987510596027),
    (974505548514, 970169219740),
    (965834860370, 964388766098),
    (962944633549, 962461949924),
    (961981225462, 961819678435),
    (961660089718, 961605588129),
    (961553044565, 961534224757),
    (961517362879, 961510436987),
    (961505468994, 961502507738),
    (961501504369, 961499864657),
    (961500182829, 961499700000)]

/-- num/den is 1/(3 δ A) + (1/δ + δ e)/(3 T) for
δ=degreeScale/scale, A=base/scale, e=width/scale, T=child/scale. -/
def valid (parent width child : Nat) (source : Bool) : Bool :=
  let g := scale
  let d := degreeScale
  let den := 3*d*base*g*child
  let num := g^3*child + base*(g^3+d^2*width)
  let sourceChild := if source then child else 0
  decide (0 < den ∧ base ≤ child ∧ child < parent ∧ child < width ∧
    g^3 < 3*d*base*base ∧ g^3 < 3*d*base*width ∧
    18*g^3 < 15*d^2*width ∧ g^2 < d*width ∧
    g*num < budget*den ∧
    (parent+sourceChild)*den + g*num < 2*width*den)

def chain (parent : Nat) (source : Bool) : List (Nat × Nat) → Bool
  | [] => parent == base
  | (width,child) :: rest => valid parent width child source && chain child false rest

set_option maxRecDepth 10000 in
theorem auxiliaryCertificate :
    boxes.length = 20 ∧ chain (1024*scale) true boxes = true := by decide

end OneNorm.Auxiliary

#print axioms OneNorm.Auxiliary.auxiliaryCertificate
