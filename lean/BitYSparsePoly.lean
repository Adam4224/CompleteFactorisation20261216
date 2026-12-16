module

public import BitYSparseTrim

@[expose] public section

/-! Polynomial addition and scaling charge only visited coefficients. -/
namespace BitYSparseCode
open BitXCode BitYCost
open BitSparseCorePrice (Packed Vector)
open SparseBitPolynomial (Word)
open SparseSupportTranspose (Table)
open SparseSequentialProducts (edges)
open BitSparsePaidVector (matrix diag advance)
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 22000

variable {m c n w : ℕ} {x y z t ρ : T} {f : Word}

open BitSparsePaidValidation (binRow binMatrix fieldZero binZero)
open BitSparsePaidScan (zero)
open BitSparsePaidFold (charge Paid)
open BitSparseIndexed (tabulate keyed)
variable {B i j k l : ℕ} {p q r s : T}
open BitSparseCorePrice.Recovery (Tape)
open BitSparsePaidScan (degree trim)
variable {a b : Tape w} {W : ℕ}
variable {z' : Packed w}

def polyPlus (a b : Tape w) := BitSparsePaidPoly.plus a b
def addOut : T :=
  receipt (.mk (addPacked (.fst (index 1)) (.fst (.fst (.snd (index 1))))
    (.fst (.snd (.snd (index 1))))) (.fst .arg))
    (plus (plus (addFee (.fst (index 1))) (fee .arg)) (lit 4))
def polyAddBody : T :=
  .branch (.fst (.snd .arg)) (receipt (.snd (.snd .arg)) (lit 1))
    (.branch (.snd (.snd .arg)) (receipt (.fst (.snd .arg)) (lit 1))
      (.app (.lam addOut)
        (.app .self (.mk (.fst .arg) (.mk (.snd (.fst (.snd .arg))) (.snd (.snd (.snd .arg))))))))

theorem poly_add (ha : TapeRep w a x) (hb : TapeRep w b y) (ok : (polyPlus a b).work≤B) (ρ : T) :
    ∃ u,Within polyAddBody (push (.pair (num w) (.pair x y)) polyAddBody ρ)
      (paid u (polyPlus a b).work) ((polyPlus a b).work*unitTime w B) ∧
      TapeRep w (polyPlus a b).value u := by
  induction a generalizing x b y with
  | nil =>
    change x=.nil at ha
    subst x
    have eq : (polyPlus ([] : Tape w) b).work=1 ∧ (polyPlus ([] : Tape w) b).value=b := by
      cases b <;> exact ⟨rfl,rfl⟩
    rw [eq.1,eq.2]
    exact ⟨_,(Within.arg.right.left.no (paid_eval Within.arg.right.right .literal)).mono
      (by unfold unitTime; omega),hb⟩
  | cons d a ih =>
    obtain ⟨u,x,rfl,hu,hx⟩ := ha
    cases b with
    | nil =>
      change y=.nil at hb
      subst y
      refine ⟨_,(Within.arg.right.left.yes (Within.arg.right.right.no
        (paid_eval Within.arg.right.left .literal))).mono ?_,u,x,rfl,hu,hx⟩
      change _ ≤ 1*unitTime w B
      unfold unitTime
      omega
    | cons e b =>
      obtain ⟨v,y,rfl,hv,hy⟩ := hb
      change 8*(w+1)+(polyPlus a b).work+4≤B at ok
      obtain ⟨r,er,hr⟩ := ih hx hy (by omega)
      let args := T.pair (num w) (.pair (.pair u x) (.pair v y))
      let env := push args polyAddBody ρ
      let out := push (paid r (polyPlus a b).work) addOut env
      have cap := idx 1 args (env:=out) rfl
      have recd := (Within.self (x:=args)).app (Within.arg.left.mk
        (Within.arg.right.left.right.mk Within.arg.right.right.right)) er
      obtain ⟨q,eq,hq⟩ := add_packed hu hv cap.left cap.right.left.left cap.right.right.left
      have fee := fee_eval cap.left (show 8*(w+1)≤B by omega)
      have bill := plusB (plusB fee Within.arg.right.left
        (show 8*(w+1)+(polyPlus a b).work≤B by omega)) .literal ok
      refine ⟨_,(Within.arg.right.left.yes (Within.arg.right.right.yes
        (Within.lam.app recd (paid_eval (eq.mk Within.arg.left) bill)))).mono ?_,_,_,rfl,hq,hr⟩
      change _ ≤ (8*(w+1)+(polyPlus a b).work+4)*unitTime w B
      simp only [Nat.add_mul _ _ (unitTime w B)]
      unfold unitTime
      omega

open BitSparsePaidPoly (scale)

def polyScaled : T :=
  receipt (.mk (.fst .arg) (.fst (index 1)))
    (plus (plus (fee .arg) (fee (index 1))) (lit 4))
def polyTerm : T :=
  .app (.lam polyScaled) (productCode (.fst (.fst (index 1))) (.snd (.fst (index 1)))
    (.fst (.snd (index 1))) (.fst (.snd (.snd (index 1)))))
def polyScale : T :=
  .branch (.snd (.snd .arg)) (receipt (lit 0) (lit 1))
    (.app (.lam polyTerm) (.app .self
      (.mk (.fst .arg) (.mk (.fst (.snd .arg)) (.snd (.snd (.snd .arg)))))))

theorem poly_scale (hf : f.length≤w+1) (h : RW f x) (hu : RPacked w z' y) (ha : TapeRep w a z)
    (ok : (scale f hf z' a).work≤B) (ρ : T) :
    ∃ u,Within polyScale (push (.pair (.pair (num w) x) (.pair y z)) polyScale ρ)
      (paid u (scale f hf z' a).work) ((scale f hf z' a).work*unitTime w B) ∧
      TapeRep w (scale f hf z' a).value u := by
  induction a generalizing z with
  | nil =>
    change z=.nil at ha
    subst z
    refine ⟨.nil,(Within.arg.right.right.no (paid_eval .literal .literal)).mono ?_,rfl⟩
    change _ ≤ 1*unitTime w B
    unfold unitTime
    omega
  | cons d a ih =>
    obtain ⟨v,z,rfl,hv,hz⟩ := ha
    let m := (BitSparsePaidFold.mul f hf z' d).work
    let n := (scale f hf z' a).work
    change m+n+4≤B at ok
    obtain ⟨r,er,hr⟩ := ih hz (show n≤B by omega)
    let args := T.pair (.pair (num w) x) (.pair y (.pair v z))
    let env := push args polyScale ρ
    let sub := push (paid r n) polyTerm env
    have cap := idx 1 args (env:=sub) rfl
    have recd := (Within.self (x:=args)).app (Within.arg.left.mk
      (Within.arg.right.left.mk Within.arg.right.right.right)) er
    obtain ⟨u,eu,hu'⟩ := product_counted hf h hu hv cap.left.left cap.left.right
      cap.right.left cap.right.right.left
    rw [←(BitSparsePaidFold.mul f hf z' d).agrees] at hu'
    let out := push (paid u m) polyScaled sub
    have prev := idx 1 (paid r n) (env:=out) rfl
    have bill := plusB (plusB Within.arg.right.left prev.right.left
      (show m+n≤B by omega)) .literal ok
    have ret := paid_eval (Within.arg.left.mk prev.left) bill
    refine ⟨_,(Within.arg.right.right.yes (Within.lam.app recd (Within.lam.app eu ret))).mono
      ?_,_,_,rfl,hu',hr⟩
    change _ ≤ (m+n+4)*unitTime w B
    simp only [Nat.add_mul _ _ (unitTime w B)]
    unfold n unitTime
    omega

end BitYSparseCode
set_option linter.hashCommand false in
#print axioms BitYSparseCode.poly_scale
