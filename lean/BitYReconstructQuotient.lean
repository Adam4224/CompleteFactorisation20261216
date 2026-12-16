module

public import BitYReconstructCenter

@[expose] public section

/-! Word quotient and centering, with the debit charged at each
coefficient and included verbatim in the returned clock value. -/
namespace BitYReconstruct
open BitXCode BitYCost
open LiteralPublicOrder (Word)
open BitPublicOrderClock (Run width)
open BitPublicLiftClock (divideTicks mapRun quotientRun centerRun)

set_option maxRecDepth 18000
set_option maxHeartbeats 5000000

def divideItemWork (B : ℕ) := feeBook B+500
def divideWordWork (B : ℕ) := divideItemWork B+loopOver B+100

theorem divide_ticks_width (A : ℕ) (a q : ℤ) : width a+width q+1≤divideTicks A a q := by
  let u := width a+width q+1
  have pos : 0<u := by unfold u; omega
  change u≤16*(A+1)*u^2
  exact ((Nat.le_mul_of_pos_right u pos).trans_eq (pow_two u).symm).trans
    (Nat.le_mul_of_pos_left _ (by positivity))

def quotientOp := divInt .arg (.snd .outer)
def centerOp := centerHead (.snd .outer) .arg

def divideMapHead (operation : T) : T :=
  .mk operation (divDebit (.fst .outer) .arg (.snd .outer))

def divideMap (operation M Q P : T) :=
  meterMap (.mk (.literal (divideMapHead operation)) (.mk M Q)) (suc M) P

def quotientCode := divideMap quotientOp
def centerCode := divideMap centerOp

def divideOne (A : ℕ) (q : ℤ) (f : ℤ → ℤ) (a : ℤ) : Run ℤ := (f a,divideTicks A a q)

theorem divide_map_eq (A : ℕ) (q : ℤ) (f : ℤ → ℤ) (p : Word) :
    mapRun A q f p = (p.map f,mapBill (divideOne A q f) (A+1) p) := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    simp only [mapRun,ih,List.map_cons,mapBill,List.foldr_cons,divideOne]

theorem divide_call {operation : T} {A B : ℕ} {q a : ℤ} {f : ℤ → ℤ}
    (fit : (divideTicks A a q).size≤B)
    (body : Within operation (push (integer a) (divideMapHead operation) (.pair (num A) (integer q)))
      (integer (f a)) (6+250*divideTicks A a q)) :
    Call (.pair (divideMapHead operation) (.pair (num A) (integer q))) (integer a)
      (runTree integer (divideOne A q f a)) (divideItemWork B*divideTicks A a q) := by
  let e := push (integer a) (divideMapHead operation) (.pair (num A) (integer q))
  have m : Within (.fst .outer) e (num A) 4 := Within.outer.left
  have a' : Within .arg e (integer a) 2 := Within.arg
  have q' : Within (.snd .outer) e (integer q) 4 := Within.outer.right
  have d := div_debit m a' q' fit
  have width := divide_ticks_width A a q
  have pos : 0 < divideTicks A a q := by omega
  have bm := Nat.le_mul_of_pos_right (feeBook B+30) pos
  have book : divideItemWork B*divideTicks A a q≥
      386*divideTicks A a q+(feeBook B+30)*divideTicks A a q := by
    rw [← Nat.add_mul]
    exact Nat.mul_le_mul_right _ (by unfold divideItemWork; omega)
  exact .body ((Within.mk body d).mono (by omega))

theorem divide_map_counted {op M Q P ρ : T} {A B i j k : ℕ} {q : ℤ} {p : Word} {f : ℤ → ℤ}
    (m : Within M ρ (num A) i) (hq : Within Q ρ (integer q) j) (hp : Within P ρ (wordTree p) k)
    (fit : (mapRun A q f p).2.size≤B)
    (body : ∀ a ∈ p, Within op (push (integer a) (divideMapHead op) (.pair (num A) (integer q)))
      (integer (f a)) (6+250*divideTicks A a q)) :
    Within (divideMap op M Q P) ρ (runTree wordTree (mapRun A q f p))
      (i+i+j+k+divideWordWork B*(mapRun A q f p).2) := by
  let g := divideOne A q f
  rw [divide_map_eq] at fit ⊢
  have base : (A+1).size≤B := by
    apply le_trans _ fit
    rw [mapBill_sum]
    exact Nat.size_le_size (Nat.le_add_left _ _)
  have ad := (Nat.size_le_size (Nat.le_succ A)).trans base
  have good (a : ℤ) (h : a∈p) : Call (.pair (divideMapHead op) (.pair (num A) (integer q)))
      (integer a) (runTree integer (g a)) (divideItemWork B*(g a).2) :=
    divide_call ((Nat.size_le_size (mapBill_ge g (A+1) h)).trans fit) (body a h)
  have out := meter_map_counted g integer integer p
    (Within.mk (Within.literal (y:=divideMapHead op)) (Within.mk m hq)) (suc_small m ad) hp fit good
  have count := map_count_le (fun a => (g a).2) (xs:=p) (fun a _ => by
    have wd := divide_ticks_width A a q
    change 0<divideTicks A a q
    omega)
  have bound := Nat.mul_le_mul_right (loopOver B) count
  have e : 15*B+25≤divideWordWork B*(A+1) := by
    have l := Nat.le_mul_of_pos_right (divideWordWork B) (show 0<A+1 by omega)
    unfold divideWordWork loopOver at l ⊢
    omega
  have sums : (p.map (fun a => divideItemWork B*(g a).2)).sum+p.length*loopOver B≤
      divideWordWork B*(p.map (fun a => (g a).2)).sum := by
    rw [list_sum_scale]
    apply (Nat.add_le_add_left bound _).trans
    rw [Nat.mul_comm ((p.map (fun a => (g a).2)).sum),←Nat.add_mul]
    exact Nat.mul_le_mul_right _ (by unfold divideWordWork; omega)
  refine out.mono ?_
  rw [mapBill_sum,Nat.mul_add]
  change _ ≤ i+i+j+k+
    (divideWordWork B*(p.map (fun a => (g a).2)).sum+divideWordWork B*(A+1))
  omega

theorem quotient_counted {M Q P ρ : T} {A B i j k : ℕ} {q : ℤ} {p : Word}
    (m : Within M ρ (num A) i) (hq : Within Q ρ (integer q) j) (hp : Within P ρ (wordTree p) k)
    (fit : (quotientRun A q p).2.size≤B) :
    Within (quotientCode M Q P) ρ (runTree wordTree (quotientRun A q p))
      (i+i+j+k+divideWordWork B*(quotientRun A q p).2) := by
  refine divide_map_counted m hq hp fit (fun a _ => ?_)
  have ex := div_int
    (Within.arg (x:=integer a) (f:=.pair (divideMapHead quotientOp) (.pair (num A) (integer q))))
    Within.outer.right
  have w := int_div_fee A a q
  have qpos : 0<divideTicks A a q := by have h := divide_ticks_width A a q; omega
  exact ex.mono (by omega)

theorem center_counted {M Q P ρ : T} {A B i j k : ℕ} {q : ℤ} {p : Word}
    (m : Within M ρ (num A) i) (hq : Within Q ρ (integer q) j) (hp : Within P ρ (wordTree p) k)
    (fit : (centerRun A q p).2.size≤B) :
    Within (centerCode M Q P) ρ (runTree wordTree (centerRun A q p))
      (i+i+j+k+divideWordWork B*(centerRun A q p).2) := by
  refine divide_map_counted m hq hp fit (fun a _ => ?_)
  exact (center_head (A:=A) Within.outer.right Within.arg).mono (by omega)

end BitYReconstruct

#print axioms BitYReconstruct.quotient_counted
#print axioms BitYReconstruct.center_counted
