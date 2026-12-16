module

public import BitYReconstructFieldFeeCore

@[expose] public section

/-! The field debit adder binds all ten binary inputs once. -/
noncomputable section
namespace BitYReconstruct
open BitXCode BitYCost BitYPre
open BitYFeasible (Small)
open BitPublicModularClock (unitTicks)
set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 4000000


def fieldFee (A N n w a i v r u d : ℕ) :=
  u+d+unitTicks A N+256*(A+1)*(n+1)^4*(w.size+a+1)^2+
    64*(A+1)*(i+1)*v+64*(A+1)*(r+1)

def fieldFeeBody : T :=
  let a := suc T.arg.fst.fst.fst
  let n := T.arg.fst.fst.snd
  let len := suc T.arg.fst.snd.fst
  let w := sz T.arg.fst.snd.snd.fst
  let width := T.arg.fst.snd.snd.snd
  let scan := times (times (times (natural 256) a) (Fee.square (Fee.square len)))
    (Fee.square (suc (plus w width)))
  let base := times (natural 64) a
  let ids := times (times base (suc T.arg.snd.fst.fst)) T.arg.snd.fst.snd
  let reports := times base (suc T.arg.snd.snd.fst)
  let sub := plus T.arg.snd.snd.snd.fst T.arg.snd.snd.snd.snd
  plus (plus (plus (plus sub (unitDebit T.arg.fst.fst.fst n)) scan) ids) reports

def fieldFeeCode (M N L W P I V R U D : T) :=
  fieldFeeBody.lam.app (((M.mk N).mk (L.mk (W.mk P))).mk ((I.mk V).mk (R.mk (U.mk D))))

def fieldFeeWork (w : ℕ) := 100*feeBook w
theorem fieldFeeWork_mono : Monotone fieldFeeWork := by
  intro a b h
  unfold fieldFeeWork feeBook
  gcongr

theorem fieldFeeWork_small : Small id fieldFeeWork := by
  have w : Small id (fun n : ℕ=>n) := Small.scale
  exact (Small.const 100).mul ((Small.const 1000).mul ((w.add (.const 1)).pow 2))

theorem field_fee_counted {A N n w a i v r u d B : ℕ}
    {M Z L W P I V R U D ρ : T} {i₁ i₂ i₃ i₄ i₅ i₆ i₇ i₈ i₉ i₀ : ℕ}
    (_pos : 0<N) (visits : 0<v) (fit : (fieldFee A N n w a i v r u d).size≤B)
    (ha : Within M ρ (num A) i₁) (hn : Within Z ρ (num N) i₂)
    (hl : Within L ρ (num n) i₃) (hw : Within W ρ (num w) i₄)
    (hp : Within P ρ (num a) i₅) (hi : Within I ρ (num i) i₆)
    (hv : Within V ρ (num v) i₇) (hr : Within R ρ (num r) i₈)
    (hu : Within U ρ (num u) i₉) (hd : Within D ρ (num d) i₀) :
    Within (fieldFeeCode M Z L W P I V R U D) ρ (num (fieldFee A N n w a i v r u d))
      (i₁+i₂+i₃+i₄+i₅+i₆+i₇+i₈+i₉+i₀+fieldFeeWork (B+N.size+w.size+1)) := by
  let vals := T.pair (.pair (.pair (num A) (num N)) (.pair (num n) (.pair (num w) (num a))))
    (.pair (.pair (num i) (num v)) (.pair (num r) (.pair (num u) (num d))))
  have x := Within.arg (x:=vals) (f:=.pair fieldFeeBody ρ)
  have aa := (Fee.read B x.left.left.left).suc'
  have base := (Fee.fixed B 64 _).mul aa (by decide) (by omega)
  have c := (Fee.fixed B 256 _).mul aa (by decide) (by omega)
  have l := (Fee.read B x.left.right.left).suc'.four (by omega)
  have wd := ((Fee.read B (size_apply x.left.right.right.left)).add
    (Fee.read B x.left.right.right.right)).suc'.sq (by omega)
  have scan := (c.mul l (by positivity) (by positivity)).mul wd (by positivity) (by positivity)
  have ids := (base.mul (Fee.read B x.right.left.left).suc' (by positivity) (by omega)).mul
    (Fee.read B x.right.left.right) (by positivity) visits
  have records := base.mul (Fee.read B x.right.right.left).suc' (by positivity) (by omega)
  have sub := (Fee.read B x.right.right.right.left).add (Fee.read B x.right.right.right.right)
  have unit := Fee.unit B x.left.left.left x.left.left.right
  have done := ((((sub.add unit).add scan).add ids).add records) fit
  have args := ((ha.mk hn).mk (hl.mk (hw.mk hp))).mk ((hi.mk hv).mk (hr.mk (hu.mk hd)))
  exact (Within.app .lam args done).mono (by unfold fieldFeeWork feeBook; nlinarith)

end BitYReconstruct
set_option linter.hashCommand false in
#print axioms BitYReconstruct.field_fee_counted
