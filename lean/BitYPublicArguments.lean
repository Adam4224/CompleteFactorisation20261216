module

public import BitYCertifiedPublic
public import BitYPreResidue

@[expose] public section

/-! Arithmetic arguments of the installed public transaction. Both
quotients test divisibility before paying for division. -/
noncomputable section
namespace BitYPublic.Arguments
open BitXCode BitYCost
open BitXCode (index)
open BitYSparseCode (idx push)
open BitYPre (mod_apply eq_apply mul_apply sub_apply)
open BitYArithmetic (divCost size_mul)
open YPrograms.code.BitAuxiliaryPaidTrial
set_option autoImplicit false
set_option maxHeartbeats 3100000
set_option maxRecDepth 26000

def put : List T → T → T → T
  | [],_,ρ => ρ
  | v::vs,p,ρ => put vs p.right (push v p.right ρ)

variable {a b c e ρ t : T} {d q x y Q r W K i j k l : ℕ} {F : FieldIncidences.Form d}

def dividePrice (w : ℕ) := 2*(w*(159*w+192))+250

theorem divide_counted (hq : Within a ρ (num q) i) (hx : Within b ρ (num x) j) :
    Within (.app (.app divide a) b) ρ (num (BitAuxiliaryPaidTrial.divide q x))
      (i+j+dividePrice x.size) := by
  let env := put [num q,num x] divide ρ
  have m := idx 0 (num x) (env:=env) rfl
  have n := idx 1 (num q) (env:=env) rfl
  have test := eq_apply (mod_apply m n) (Within.literal (y:=num 0))
  have h : divCost x q ≤ x.size*(159*x.size+192) :=
    Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_left _ (min_le_left _ _)) _)
  have s : (0:ℕ).size=0 := rfl
  unfold BitAuxiliaryPaidTrial.divide
  split
  next yes =>
    rw [decide_eq_true yes] at test
    obtain ⟨_,a',m'⟩ := m
    obtain ⟨_,b',n'⟩ := n
    have run := Within.yes (a:=.literal (num 0)) test (BitYArithmetic.div_counted m' n')
    exact (Within.app (.app .lam hq .lam) hx run).mono (by unfold dividePrice; omega)
  next no =>
    rw [decide_eq_false no] at test
    have run := Within.no (b:=.app (.app divCode (index 0)) (index 1)) test (Within.literal (y:=num 0))
    exact (Within.app (.app .lam hq .lam) hx run).mono (by unfold dividePrice; omega)

def rationalPrice (Q r x y : ℕ) :=
  r.size*(64*y.size+60)+Q.size*(64*x.size+60)+15*(r.size+y.size)+106*(Q.size+x.size)+
    dividePrice (r.size+y.size)+180

theorem rational_counted (hq : Within a ρ (num q) i) (hQ : Within b ρ (num Q) j)
    (hr : Within c ρ (num r) k) (hv : Within e ρ (.pair (num x) (num y)) l) :
    Within (.app (.app (.app (.app rationalArg a) b) c) e) ρ
      (num (BitAuxiliaryPaidTrial.rationalArg q Q r (x,y))) (i+j+k+l+rationalPrice Q r x y) := by
  let env := put [num q,num Q,num r,.pair (num x) (num y)] rationalArg ρ
  have v := idx 0 (.pair (num x) (num y)) (env:=env) rfl
  have m := idx 2 (num Q) (env:=env) rfl
  have n := idx 1 (num r) (env:=env) rfl
  have left := mul_apply n (Within.app .lam v Within.arg.snd)
  have right := mul_apply m (Within.app .lam v Within.arg.fst)
  have run := divide_counted (idx 3 (num q) (env:=env) rfl) (sub_apply left right)
  have u := size_mul r y
  have w := size_mul Q x
  have s : (r*y-Q*x).size ≤ r.size+y.size := (Nat.size_le_size (Nat.sub_le _ _)).trans u
  have cap : dividePrice (r*y-Q*x).size ≤ dividePrice (r.size+y.size) := by
    unfold dividePrice
    gcongr
  exact (Within.app (.app (.app (.app .lam hq .lam) hQ .lam) hr .lam) hv run).mono
    (by unfold rationalPrice; omega)

def algebraicPrice (d W K x y : ℕ) :=
  Norm.cost d W K x y + dividePrice (W+(d*x.size+1)+(d*y.size+1)+(d+1))+36

theorem algebraic_counted (coef : ∀ h : Fin (d+1), Call t (num h.val) (integer (F h)) K)
    (width : ∀ h, (F h).natAbs.size ≤ W)
    (hd : Within a ρ (num d) i) (hq : Within b ρ (num q) j)
    (hf : Within c ρ t k) (hv : Within e ρ (.pair (num x) (num y)) l) :
    Within (.app (.app (.app (.app algebraicArg a) b) c) e) ρ
      (num (BitAuxiliaryPaidTrial.algebraicArg q F (x,y))) (i+j+k+l+algebraicPrice d W K x y) := by
  let env := put [num d,num q,t,.pair (num x) (num y)] algebraicArg ρ
  have v := idx 0 (.pair (num x) (num y)) (env:=env) rfl
  have z := Norm.counted coef width (idx 3 (num d) (env:=env) rfl) (idx 1 t (env:=env) rfl) v
  have run := divide_counted (idx 2 (num q) (env:=env) rfl) z
  let s : Norm.Input := ⟨d,F,t,W,K,x,y,coef,width⟩
  have h := Norm.width s (s.d+1) le_rfl
  rw [Norm.answer] at h
  have h' : (BitPrivateInternalInput.norm F (x,y)).size ≤ W+(d*x.size+1)+(d*y.size+1)+(d+1) := h
  have cap : dividePrice (BitPrivateInternalInput.norm F (x,y)).size ≤
      dividePrice (W+(d*x.size+1)+(d*y.size+1)+(d+1)) := by
    unfold dividePrice
    gcongr
  exact (Within.app (.app (.app (.app .lam hd .lam) hq .lam) hf .lam) hv run).mono
    (by unfold algebraicPrice; omega)

end BitYPublic.Arguments
#print axioms BitYPublic.Arguments.algebraic_counted
#print axioms BitYPublic.Arguments.rational_counted
