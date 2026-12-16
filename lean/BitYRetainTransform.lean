module

public import BitYRetainIterate

@[expose] public section

/-! Complete the reduction by a coordinate transform and two exact
signed quotients. Bind the Hermite columns, reduced matrix and final
two columns before exposing their respective coordinates. -/
namespace BitYGauss
open BitXCode BitYCost
open BitYFeasible (Small Fast Num)
open BitYMetadata (Signed)
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 24000
variable {S U : Type} {e : S → T} {w : S → ℕ}

open BitYRetainGauss (vector)
open PrivateProductHNF PrivateIdealBasis
variable {d : S → ℤ} {x y : ∀ s, Zsqrtd (d s)} {z : S → ℤ}

open PrivateCanonicalProduct (PairCode)
open EllipticGaussReduction (Basis)
open ConcretePrivateMultiplier (dot leading middle)

def repr (o : PairCode) := T.pair (num o.a) (.pair (integer o.r) .nil)
def result {D : ℤ} (o : PairCode × (Zsqrtd D × Zsqrtd D)) :=
  T.pair (repr o.1) (.pair (vector o.2.1) (vector o.2.2))

def normalized {D : ℤ} (z u : Zsqrtd D) :=
  result (⟨(leading z u).toNat,middle z u⟩,z,u)

theorem shared {v : S → T} (hd : Signed e w d) (a : Vec e w x) (b : Vec e w y)
    (k : ∀ {r : S → T}, Signed r w d → Vec r w x → Vec r w y → Fast r w v) :
    Fast e w v := by
  let r := fun s => T.pair (integer (d s)) (.pair (vector (x s)) (vector (y s)))
  have h : Fast r w (fun s => .pair (integer (d s)) (.pair (vector (x s)) (vector (y s)))) :=
    .input
  have g := k ⟨hd.width,h.left⟩ ⟨a.real,a.imag,h.right.left⟩ ⟨b.real,b.imag,h.right.right⟩
  exact Fast.bind (e:=r) (w:=w) id (hd.fast.pair (a.fast.pair b.fast)) g

theorem pairing (hd : Signed e w d) (a : Vec e w x) (b : Vec e w y) :
    Signed e w (fun s => dot (x s) (y s)) :=
  (a.re.mul b.re).sub ((hd.mul a.im).mul b.im)

theorem quadratic (hd : Signed e w d) (a : Vec e w x) (b : Vec e w y) :
    FormPlan e w (fun s => rawForm (x s) (y s)) :=
  ⟨pairing hd a a,(Signed.const 2).mul (pairing hd a b),pairing hd b b⟩

theorem normalize (hd : Signed e w d) (a : Vec e w x) (b : Vec e w y) :
    Fast e w (fun s => normalized (x s) (y s)) := by
  apply shared hd a b
  intro r c u v
  have det := (u.re.mul v.im).sub (u.im.mul v.re)
  have top := BitYRatio.positive (quotient (pairing c u u) det)
  have mid := quotient (pairing c u v) det
  exact (top.fast.pair (mid.fast.pair (.const .nil))).pair (u.fast.pair v.fast)

theorem transform_result {f : S → Basis} (hd : Signed e w d)
    (a : Vec e w x) (b : Vec e w y) (B : BasisPlan e w f) :
    Fast e w (fun s =>
      let o := transform (x s) (y s) (f s)
      normalized o.1 o.2) := by
  let r := fun s => T.pair (e s) (mat (f s))
  have j : Fast r w (fun s => .pair (e s) (mat (f s))) := .input
  have u : Vec r w x := ⟨a.real,a.imag,Fast.bind id j.left a.fast⟩
  have v : Vec r w y := ⟨b.real,b.imag,Fast.bind id j.left b.fast⟩
  have p : BasisPlan r w f := ⟨B.width,j.right⟩
  have h := normalize (hd.bind id j.left)
    ((u.smul p.x).add (v.smul p.y)) ((u.smul p.u).add (v.smul p.v))
  exact Fast.bind (e:=r) (w:=w) id ((Fast.input (e:=e) (w:=w)).pair B.fast) h

theorem reduce_columns (hd : Signed e w d) (a : Vec e w x) (b : Vec e w y)
    (cap : Small w (fun s => peak (rawForm (x s) (y s)))) :
    Fast e w (fun s =>
      let B := PrivateBoundedGauss.reduce (rawForm (x s) (y s))
      let o := transform (x s) (y s) B
      normalized o.1 o.2) := by
  apply shared hd a b
  intro r c u v
  exact transform_result c u v ((quadratic c u v).finish cap)

def shape (D : ℤ) (I J : PairCode) :=
  let xs := product D I.a J.a I.r J.r
  rawForm (horizontal xs) (adjust xs)

theorem reduction {I J : S → PairCode} (hd : Signed e w d)
    (ha : Num e w (fun s => (I s).a)) (hr : Signed e w (fun s => (I s).r))
    (ht : Num e w (fun s => (J s).a)) (hk : Signed e w (fun s => (J s).r))
    (cap : Small w (fun s => peak (shape (d s) (I s) (J s)))) :
    Fast e w (fun s => result (PairCode.reduce (d s) (I s) (J s))) := by
  obtain ⟨a,b⟩ := Vec.built hd ha ht hr hk
  exact reduce_columns hd a b cap

end BitYGauss
#print axioms BitYGauss.reduction
