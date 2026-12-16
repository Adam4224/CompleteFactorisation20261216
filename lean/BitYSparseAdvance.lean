module

public import BitYSparseAdvanceCore

@[expose] public section

/-! Closed Y compiler adapters for the packed diagonal and advance.
Bindings of proof terms are ignored by the program. -/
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

variable {fw : Table m (List (Fin c))} {bw : Table c (List (Fin m))}
    {d v : Vector m w} {e : Vector c w}

variable {tf tfw tbw td te tv ta tb : T}

def transition := advCode (mount (index 9) (index 8) (index 7) (index 6) (index 4) (index 3) (index 2) (index 1)) (index 0)

theorem advance_correct (hf : f.length≤w+1) (h : RW f tf)
    (hfw : RSupport m c fw tfw) (hbw : RSupport c m bw tbw)
    (hd : RVector m w d td) (he : RVector c w e te) (hv : RVector m w v tv)
    (em : Within (index 9) ρ (num m) 20)
    (ec : Within (index 8) ρ (num c) 18)
    (ew : Within (index 7) ρ (num w) 16)
    (ef : Within (index 6) ρ tf 14)
    (efw : Within (index 4) ρ tfw 10)
    (ebw : Within (index 3) ρ tbw 8)
    (ed : Within (index 2) ρ td 6)
    (ee : Within (index 1) ρ te 4)
    (ev : Within (index 0) ρ tv 2) :
    Realizes (RR (RVector m w)) (advance f hf fw bw d e v) transition ρ := by
  have cap := ((em.mk ec).mk (ew.mk ef)).mk ((efw.mk ebw).mk (ed.mk ee))
  obtain ⟨_,ev',hv'⟩ := advance_counted hf (f:=f) (fw:=fw) (bw:=bw) (d:=d) (e:=e)
    (x:=(.pair (.pair (.pair (num m) (num c)) (.pair (num w) tf))
      (.pair (.pair tfw tbw) (.pair td te))))
    ⟨rfl,rfl,rfl,h,hfw,hbw,hd,he⟩ hv cap ev
  exact ⟨_,ev'.value,paid_rep _ hv'⟩

def scaling := diagCode (index 5) (index 4) (index 3) (index 1) (index 0)

theorem diag_correct {a b : Vector n w} (hf : f.length≤w+1) (h : RW f tf)
    (ha : RVector n w a ta) (hb : RVector n w b tb)
    (en : Within (index 5) ρ (num n) 12)
    (ew : Within (index 4) ρ (num w) 10)
    (ef : Within (index 3) ρ tf 8)
    (ea : Within (index 1) ρ ta 4)
    (eb : Within (index 0) ρ tb 2) :
    Realizes (RR (RVector n w)) (diag f hf a b) scaling ρ := by
  obtain ⟨_,ev,hv⟩ := diag_counted hf h ha hb en ew ef ea eb
  exact ⟨_,ev.value,paid_rep _ hv⟩

end BitYSparseCode
open BitYSparseCode BitXCode
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000

def YPrograms.code.BitSparsePaidVector.diag : T := (.lam (.lam (.lam (.lam (.lam (.lam scaling))))))
theorem YPrograms.correct.BitSparsePaidVector.diag (ρ : T) :
    Realizes (Arrow RN fun {n}=>
      Arrow RN fun {w}=>
      Arrow RW fun f=>
      Arrow (Erased (f.length≤w+1)) fun _hf=>
      Arrow (RVector n w) fun _a=>
      Arrow (RVector n w) fun _b=>
      RR (RVector n w))
    (@_root_.BitSparsePaidVector.diag) YPrograms.code.BitSparsePaidVector.diag ρ := by
  apply Realizes.lam
  rintro n _ rfl
  apply Realizes.lam
  rintro w _ rfl
  apply Realizes.lam
  intro f tf hword
  apply Realizes.lam
  intro hf thf hhf
  apply Realizes.lam
  intro a ta ha
  apply Realizes.lam
  intro b tb hb
  apply diag_correct hf hword ha hb
  all_goals exact idx _ _ rfl


def YPrograms.code.BitSparsePaidVector.advance : T := (.lam (.lam (.lam (.lam (.lam (.lam (.lam (.lam (.lam (.lam transition))))))))))
theorem YPrograms.correct.BitSparsePaidVector.advance (ρ : T) :
    Realizes (Arrow RN fun {m}=>
      Arrow RN fun {c}=>
      Arrow RN fun {w}=>
      Arrow RW fun f=>
      Arrow (Erased (f.length≤w+1)) fun _hf=>
      Arrow (RSupport m c) fun _fw=>
      Arrow (RSupport c m) fun _bw=>
      Arrow (RVector m w) fun _d=>
      Arrow (RVector c w) fun _e=>
      Arrow (RVector m w) fun _v=>
      RR (RVector m w))
    (@_root_.BitSparsePaidVector.advance) YPrograms.code.BitSparsePaidVector.advance ρ := by
  apply Realizes.lam
  rintro m _ rfl
  apply Realizes.lam
  rintro c _ rfl
  apply Realizes.lam
  rintro w _ rfl
  apply Realizes.lam
  intro f tf hword
  apply Realizes.lam
  intro hf thf hhf
  apply Realizes.lam
  intro fw tfw hfw
  apply Realizes.lam
  intro bw tbw hbw
  apply Realizes.lam
  intro d td hd
  apply Realizes.lam
  intro e te he
  apply Realizes.lam
  intro v tv hv
  apply advance_correct hf hword hfw hbw hd he hv
  all_goals exact idx _ _ rfl

set_option linter.hashCommand false in
#print axioms YPrograms.correct.BitSparsePaidVector.advance
