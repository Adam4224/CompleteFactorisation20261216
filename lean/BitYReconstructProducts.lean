module

public import BitYReconstructCombineProducts
public import BitYReconstructPoints

@[expose] public section

noncomputable section
namespace BitYReconstruct
open BitXCode BitYCost
open BitYPublic (RAtom RWord RRecords)
open MainInternalRequestLoop (Atom)
open PrivateWordProduct (Records)
open LiteralPhysicalFieldData (atomWord copies)
open LiteralPublicOrder (Word initial)
open BitPublicOrderClock (Run width mulTicks scaleRun productRun)
open BitPublicBackendClock (atomsRun productsOn)
set_option maxRecDepth 24000
set_option maxHeartbeats 2400000
variable {x y z ρ u t r : T} {A B i j k l n : ℕ}

open NativeInitializedField (Proposal)
variable {N : ℕ}

def productsBody : T :=
  let low := T.arg.snd.snd.fst
  let rs := T.arg.snd.snd.snd
  .app (.lam multiplyProducts) (.mk T.arg.fst (.mk T.arg.snd.fst (.mk low
    (.mk (measureWord low) (.mk (measureWord rs) (pointsCode rs))))))

def productsCode (M H L R : T) : T := .app (.lam productsBody) (.mk M (.mk H (.mk L R)))

def productsWork (B : ℕ) := combineProductsWork B+3*(15*B+100)+180

theorem products_le (B d n m bill : ℕ) (h : d+n+m+1≤bill) :
    1+(3+(4+(5+(5+d*(15*B+18)+6+(5+n*(15*B+18)+6+
        (5+m*(15*B+100)+n*60+7)+1)+1)+1)+1)+1)+combineProductsWork B*bill+1≤productsWork B*bill := by
  have u := Nat.mul_le_mul (show d≤bill by omega) (show 15*B+18≤15*B+100 by omega)
  have v := Nat.mul_le_mul (show n≤bill by omega) (show 15*B+18≤15*B+100 by omega)
  have w := Nat.mul_le_mul_right (15*B+100) (show m≤bill by omega)
  have f := Nat.mul_le_mul_right 60 (show n≤bill by omega)
  have g := Nat.le_mul_of_pos_right 120 (show 0<bill by omega)
  rw [Nat.mul_comm bill] at u v w f
  unfold productsWork
  rw [Nat.add_mul _ 180,Nat.add_mul (combineProductsWork B),Nat.mul_assoc 3]
  omega

theorem products_body (A : ℕ) (P : Proposal N n) (low : Word) (rs : Records)
    (rep : RRecords rs t) (fit : (productsOn A P low rs).2.size≤B) (ρ : T) :
    Within productsBody (push (.pair (num A) (.pair (integer P.A) (.pair (wordTree low) t))) productsBody ρ)
      (runTree pairWords (productsOn A P low rs)) (productsWork B*(productsOn A P low rs).2) := by
  let e := push (.pair (num A) (.pair (integer P.A) (.pair (wordTree low) t))) productsBody ρ
  have arg : Within .arg e (.pair (num A) (.pair (integer P.A) (.pair (wordTree low) t))) 2 := .arg
  have lo : Within T.arg.snd.snd.fst e (wordTree low) 5 := arg.snd.snd.fst
  have rows : Within T.arg.snd.snd.snd e t 5 := arg.snd.snd.snd
  have fee : productsFee A low.length (copies rs).length rs.length P.A ≤ (productsOn A P low rs).2 :=
    Nat.le_add_left _ _
  have h := (fee_ge _ _ _ _ _).trans fee
  have small {u : ℕ} (hu : u≤(productsOn A P low rs).2) := (Nat.size_le_size hu).trans fit
  have d := word_length lo (small (by omega))
  have nr : Within (measureWord T.arg.snd.snd.snd) e (num rs.length)
      (5+rs.length*(15*B+18)+6) :=
    (Within.app .lam rows (BitYScalar.length_counted rep (small (by omega)) e)).mono (by omega)
  have pts := points_counted rs rep rows (small (by omega))
  have setup := arg.fst.mk (arg.snd.fst.mk (lo.mk (d.mk (nr.mk pts))))
  have pay := combineProducts_counted A rs.length P.A low (copies rs) e (B:=B) fit
  exact (Within.app .lam setup pay).mono (products_le B low.length rs.length (copies rs).length
    (productsOn A P low rs).2 (by omega))

theorem products_counted (P : Proposal N n) (rs : Records) {M H L R : T} {low : Word}
    (m : Within M ρ (num A) i) (lead : Within H ρ (integer P.A) j)
    (lo : Within L ρ (wordTree low) k) (rows : Within R ρ t l)
    (rep : RRecords rs t) (fit : (productsOn A P low rs).2.size≤B) :
    Within (productsCode M H L R) ρ (runTree pairWords (productsOn A P low rs))
      (i+j+k+l+productsWork B*(productsOn A P low rs).2+6) :=
  (Within.app .lam (m.mk (lead.mk (lo.mk rows))) (products_body A P low rs rep fit ρ)).mono (by omega)

end BitYReconstruct
#print axioms BitYReconstruct.products_counted
