module

public import AuxiliaryRationalReference
public import AuxiliaryPointDensity
public import Auxiliary

@[expose] public section

/-! Astra 6.2. Exact profile of the printed auxiliary search, with separate
charges for its prescribed source prime and its incoming prime. -/
namespace AuxiliaryPrintedProfile
open OneNorm.Auxiliary

structure Row where
  parent : ℕ
  width : ℕ
  child : ℕ
  source : Bool
  deriving DecidableEq, Repr

def chainRows (P : ℕ) (source : Bool) : List (ℕ × ℕ) → List Row
  | [] => []
  | (w,t)::rest => ⟨P,w,t,source⟩ :: chainRows t false rest

def table := chainRows (1024*scale) true boxes

def units (a : ℕ) : ℚ := (a:ℚ)/(scale:ℚ)
def delta := units degreeScale
def baseLevel := units base
def charge (r : Row) := units r.parent + (if r.source then units r.child else 0)
def rationalLoss := 1/delta/(3*baseLevel)
def algebraicLoss (r : Row) := (1/delta+delta*units r.width)/(3*units r.child)
def rationalRoom (r : Row) := 2*units r.width-charge r-rationalLoss
def ordinaryRoom (r : Row) := rationalRoom r-algebraicLoss r

def fits (r : Row) : Bool :=
  let g := scale
  let D := degreeScale
  let A := base
  let P := r.parent+(if r.source then r.child else 0)
  let n := 3*D*A
  let den := n*g*r.child
  let num := g^3*r.child+A*(g^3+D^2*r.width)
  decide (0<r.width ∧ 0<r.child ∧ 0<r.parent ∧ r.parent≤1024*g ∧
    r.child<r.parent ∧ (r.source=true → r.parent=1024*g) ∧
    721*g*n+1000*(P*n+g^3)<1000*(2*r.width*n) ∧
    2*g*den+10^9*(P*den+g*num)<10^9*(2*r.width*den))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem checked : table.length = 20 ∧ table.all fits = true := by decide

theorem rowFits {r : Row} (hr : r∈table) :
    0 < units r.width ∧ 0 < units r.child ∧ 0 < units r.parent ∧ units r.parent ≤ 1024 ∧
    units r.child < units r.parent ∧ (r.source=true → units r.parent=1024) ∧
    721/1000 < rationalRoom r ∧ 2/10^9 < ordinaryRoom r := by
  have h := List.all_eq_true.mp checked.2 r hr
  unfold fits at h
  have hh := of_decide_eq_true h
  obtain ⟨w,t,p,pc,tc,source,rm,om⟩ := hh
  have gp : (0:ℚ)<scale := by norm_num [scale]
  have dp : (0:ℚ)<degreeScale := by norm_num [degreeScale]
  have ap : (0:ℚ)<base := by norm_num [base]
  have tp : (0:ℚ)<r.child := by exact_mod_cast t
  have wp : (0:ℚ)<r.width := by exact_mod_cast w
  have pp : (0:ℚ)<r.parent := by exact_mod_cast p
  have pcap : (r.parent:ℚ)≤1024*(scale:ℚ) := by exact_mod_cast pc
  have tparent : (r.child:ℚ)<r.parent := by exact_mod_cast tc
  refine ⟨div_pos wp gp,div_pos tp gp,div_pos pp gp,(div_le_iff₀ gp).mpr pcap,
    (div_lt_div_iff_of_pos_right gp).mpr tparent,?_,?_,?_⟩
  · intro b
    have k : (r.parent:ℚ)=1024*(scale:ℚ) := by exact_mod_cast source b
    exact (div_eq_iff gp.ne').mpr k
  · have M : (721:ℚ)*scale*(3*(degreeScale:ℚ)*base)+1000*
        (((r.parent:ℚ)+(if r.source then (r.child:ℚ) else 0))*(3*(degreeScale:ℚ)*base)+(scale:ℚ)^3)<
        1000*(2*(r.width:ℚ)*(3*(degreeScale:ℚ)*base)) := by
      cases s : r.source <;> simp only [s,Bool.false_eq_true,↓reduceIte] at rm ⊢ <;> exact_mod_cast rm
    let k : ℚ := 3*(degreeScale:ℚ)*base
    let g : ℚ := scale
    let P : ℚ := (r.parent:ℚ)+(if r.source then (r.child:ℚ) else 0)
    have denPos : 0<g*k := mul_pos gp (mul_pos (mul_pos (by norm_num) dp) ap)
    have eqn : rationalRoom r=(2*(r.width:ℚ)*k-(P*k+g^3))/(g*k) := by
      unfold rationalRoom charge rationalLoss delta baseLevel units
      dsimp only [P,g,k]
      cases s : r.source <;> simp only [s,Bool.false_eq_true,↓reduceIte] <;>
        field_simp [gp.ne',dp.ne',ap.ne'] <;> ring
    rw [eqn]
    apply (div_lt_div_iff₀ (by norm_num : (0:ℚ)<1000) denPos).mpr
    change 721*g*k+1000*(P*k+g^3)<1000*(2*(r.width:ℚ)*k) at M
    linarith only [M]
  · let D : ℚ := degreeScale
    let A : ℚ := base
    let g : ℚ := scale
    let T : ℚ := r.child
    let W : ℚ := r.width
    let den := 3*D*A*g*T
    let num := g^3*T+A*(g^3+D^2*W)
    have M : 2*g*den+10^9*(((r.parent:ℚ)+(if r.source then (r.child:ℚ) else 0))*den+g*num)<
        10^9*(2*W*den) := by
      dsimp only [D,A,g,T,W,den,num]
      cases s : r.source <;> simp only [s,Bool.false_eq_true,↓reduceIte] at om ⊢ <;> exact_mod_cast om
    let P : ℚ := (r.parent:ℚ)+(if r.source then (r.child:ℚ) else 0)
    have denPos : 0<g*den := mul_pos gp (mul_pos (mul_pos (mul_pos (mul_pos (by norm_num) dp) ap) gp) tp)
    have eqn : ordinaryRoom r=(2*W*den-(P*den+g*num))/(g*den) := by
      unfold ordinaryRoom rationalRoom charge rationalLoss algebraicLoss delta baseLevel units
      dsimp only [P,D,A,g,T,W,den,num]
      cases s : r.source <;> simp only [s,Bool.false_eq_true,↓reduceIte] <;>
        field_simp [gp.ne',dp.ne',ap.ne',tp.ne'] <;> ring
    rw [eqn]
    apply (div_lt_div_iff₀ (by norm_num : (0:ℚ)<10^9) denPos).mpr
    change 2*g*den+10^9*(P*den+g*num)<10^9*(2*W*den) at M
    linarith only [M]

noncomputable section
open Filter Real IntegerInputScales AuxiliaryPrintedScales FifthIncoming FifthOwnRationalPopulation
open scoped Topology Classical
def d : ℝ := (delta:ℝ)
def a : ℝ := (baseLevel:ℝ)
def mainD : ℝ := 83/100
def value (u : ℕ) : ℝ := (units u:ℝ)
def z (r : Row) : ℝ := (charge r:ℝ)
def childD (r : Row) : ℝ := if r.child=base then mainD else d
def parentD (r : Row) : ℝ := if r.source then mainD else d
def parentCap (r : Row) := alphabet (parentD r) (value r.parent)
def childCap (r : Row) := alphabet (childD r) (value r.child)
def logBudget (r : Row) (N : ℕ) :=
  log (parentCap r N:ℝ) + (if r.source then log (childCap r N:ℝ) else 0)

theorem constants : 0<d ∧ 0<a ∧ 0<mainD ∧ 1/d/(3*a)<a := by
  norm_num [d,a,delta,baseLevel,scale,degreeScale,base,units,mainD]

theorem realRow {r : Row} (hr : r∈table) :
    0<value r.width ∧ 0<value r.child ∧ 0<value r.parent ∧ value r.parent≤1024 ∧
    value r.child<value r.parent ∧
    (721/1000:ℝ)<2*value r.width-z r-1/d/(3*a) ∧
    (2/10^9:ℝ)<2*value r.width-z r-1/d/(3*a)-(1/d+d*value r.width)/(3*value r.child) := by
  obtain ⟨w,t,p,cap,ltc,_,rat,alg⟩ := rowFits hr
  dsimp only [ordinaryRoom,rationalRoom,rationalLoss,algebraicLoss] at rat alg
  unfold value z d a
  have rat' := (Rat.cast_lt (K:=ℝ)).mpr rat
  have alg' := (Rat.cast_lt (K:=ℝ)).mpr alg
  push_cast at rat' alg'
  exact ⟨by exact_mod_cast w,by exact_mod_cast t,by exact_mod_cast p,
    by exact_mod_cast cap,by exact_mod_cast ltc,rat',alg'⟩

theorem posDegree (r : Row) : 0<childD r ∧ 0<parentD r := by
  constructor <;> first | unfold childD | unfold parentD
  all_goals split <;> first | exact constants.1 | exact constants.2.2.1

theorem budgetScale {r : Row} (hr : r∈table) :
    Tendsto (fun N=>logBudget r N/H N) atTop (𝓝 (z r)) := by
  have h := realRow hr
  have P := alphabetScale (parentD r) (value r.parent) (posDegree r).2 h.2.2.1
  have T := alphabetScale (childD r) (value r.child) (posDegree r).1 h.2.1
  cases s : r.source
  · simpa [logBudget,parentCap,s,z,charge,value] using P
  · simpa [logBudget,parentCap,childCap,s,z,charge,value,add_div] using P.add T

end
end AuxiliaryPrintedProfile
#print axioms AuxiliaryPrintedProfile.checked
#print axioms AuxiliaryPrintedProfile.realRow
#print axioms AuxiliaryPrintedProfile.budgetScale
