module

public import BitTapeOrderTruncPorts
public import BitTapeModMount

@[expose] public section

/-! Convert the magnitude quotient and remainder to signed truncating
results, retaining the two original caller inputs. -/
namespace BitTape.Order.Trunc
open BitTape.Order.Add (term term_length)
open BitTape.Mod

def copyX := Block.copy (Sum.inl Port.x : Wide) (.inr .x) Sum.inl_ne_inr
def copyY := Block.copy (Sum.inl Port.y : Wide) (.inr .y) Sum.inl_ne_inr

def inner := copyX.seq (copyY.seq (strip.seq (divStage.seq ((normalize false).seq ((normalize true).seq cleanup)))))
def block : Block Port := Mount.hide inner

def price (a b : ℕ) : ℕ := Rem.price a b+6*(a+b)+38

theorem exec {a d : ℤ} (pos : 0<d) :
    block.Exec (bank (term a) (term d) [] []) (bank (term a) (term d) (term (quotient a d)) (term (remainder a d)))
      (price a.natAbs.size d.natAbs.size) := by
  let u := a.natAbs.size
  let v := d.natAbs.size
  let x := term a
  let y := term d
  let p := Rect.nat a.natAbs
  let q := Rect.nat d.natAbs
  let sign := Rect.Signed.sign a
  let m : Data := {x:=x,y:=y}
  let m₁ := {m with xx:=x}
  let m₂ := {m₁ with yy:=y}
  let m₃ := {m₂ with xx:=p,yy:=q,neg:=[.bit sign]}
  let magQ := a.natAbs/d.natAbs
  let magR := a.natAbs%d.natAbs
  let m₄ := {m₃ with qq:=bits (BitXHeap.encode u magQ),rr:=bits (BitXHeap.encode v magR)}
  let m₅ := {m₄ with q:=term (quotient a d),qq:=[]}
  let m₆ := {m₅ with r:=term (remainder a d),rr:=[]}
  have takeX : copyX.Exec (store m) (store m₁) (3*x.length+4) := by
    apply Block.copy_exec _ _ Sum.inl_ne_inr rfl rfl rfl
    rintro (i|i) h <;> cases i <;> first | rfl | exact (h rfl).elim
  have takeY : copyY.Exec (store m₁) (store m₂) (3*y.length+4) := by
    apply Block.copy_exec _ _ Sum.inl_ne_inr rfl rfl rfl
    rintro (i|i) h <;> cases i <;> first | rfl | exact (h rfl).elim
  have s : strip.Exec (store m₂) (store m₃) 1 :=
    sign_exec m₂ p q sign (Rect.Signed.sign d) rfl rfl
  have aFit : a.natAbs<2^u := Nat.lt_size_self _
  have dFit : d.natAbs<2^v := Nat.lt_size_self _
  have pos' := abs_pos pos
  have div : divStage.Exec (store m₃) (store m₄) (Rem.price u v) :=
    division_exec pos' aFit dFit m₃ rfl rfl rfl rfl
  have normQ : (normalize false).Exec (store m₄) (store m₅) (Normalize.price u) :=
    norm_q ((Nat.div_le_self _ _).trans_lt aFit) m₄ sign rfl rfl rfl
  have normR : (normalize true).Exec (store m₅) (store m₆) (Normalize.price v) :=
    norm_r ((Nat.mod_lt _ pos').trans dFit) m₅ sign rfl rfl rfl
  have close := cleanup_exec m₆
  change cleanup.Exec (store m₆) (store {x:=x,y:=y,q:=term (quotient a d),r:=term (remainder a d)})
    (p.length+q.length+([Cell.bit sign] : List Cell).length+8) at close
  apply Mount.hide_exec (P:=inner)
  rw [←fill,←fill]
  refine (takeX.seq (takeY.seq (s.seq (div.seq (normQ.seq (normR.seq close)))))).mono ?_
  simp only [x,y,p,q,Rect.nat,Rect.bits_length,BitXHeap.encode_length,term_length,List.length_singleton,price,Normalize.price,u,v]
  omega

end BitTape.Order.Trunc
#print axioms BitTape.Order.Trunc.exec
