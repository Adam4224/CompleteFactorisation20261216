module

public import BitYReconstructFieldFinish

@[expose] public section

/-! One reached field. All closures are ordinary values of the
interpreter. In particular the answer is passed no size bound. -/
noncomputable section
namespace BitYReconstruct.Field
open BitXCode BitYCost
open NativeMixedLedger (Archive Family FieldSlot)
open BitYFamily (slot)
open BitYReconstructArchive (Valid rows RIndex rowFee fieldArchiveWork)
open BitYPublic (RRecords)
open LiteralPublicOrder (Word)
open PrivateWordProduct (Records)
open NativeInitializedField (Proposal)
open LiteralPhysicalFieldData (low)
open BitPublicOrderClock (width Run)
open BitPublicBackendClock (fieldRun productsOn)
open BitPublicModularClock (answerRun unitTicks)
open BitArchiveProductCost (mass)
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000
variable {N k raw n A B K L U : ℕ}
variable {ar : Archive raw k} {F : Family N k} {ids : List ar.Row} {j : FieldSlot k}
variable {x t f answer ρ u v w y : T}

def afterProduct := T.app (.lam finalize) ask
def afterData := T.app (.lam afterProduct) multiplyField
def fieldBody := T.app (.lam afterData) beginField

def closure (A N : ℕ) (archive family ids answer : T) :=
  T.pair fieldBody (context A N archive family ids answer)

def code (M Z X F I R : T) :=
  T.mk (.literal fieldBody) (.mk M (.mk Z (.mk X (.mk F (.mk I R)))))

theorem code_counted {M Z X G I R : T} {a b c d e g : ℕ}
    (hm : Within M ρ (num A) a) (hn : Within Z ρ (num N) b)
    (hx : Within X ρ x c) (hf : Within G ρ f d)
    (hi : Within I ρ t e) (hr : Within R ρ answer g) :
    Within (code M Z X G I R) ρ (closure A N x f t answer) (a+b+c+d+e+g+7) :=
  (Within.literal.mk (hm.mk (hn.mk (hx.mk (hf.mk (hi.mk hr)))))).mono (by omega)

def price (B N k K L U : ℕ) := (2*K+L+localCost N L B+300)+fieldArchiveWork k B+
  productsWork B+U+2*(15*B+18)

theorem charge_le {p q i r v w total : ℕ}
    (hp : p≤total) (hq : q≤total) (hi : i≤total) (hr : r≤total)
    (ar : v+w≤fieldArchiveWork k B*(total+1)) :
    1+(2*K+L+v+100)+(1+(productsWork B*p+40)+
      (1+(U*(q+1)+70)+(i*(15*B+18)+r*(15*B+18)+w+localCost N L B)+1)+1)+1 ≤
    price B N k K L U*(total+1) := by
  have a := Nat.le_mul_of_pos_right (2*K+L+localCost N L B+300) (show 0<total+1 by omega)
  have b := Nat.mul_le_mul_left (productsWork B) (show p≤total+1 by omega)
  have c := Nat.mul_le_mul_left U (show q+1≤total+1 by omega)
  have d := Nat.mul_le_mul_left (15*B+18) (show i≤total+1 by omega)
  have e := Nat.mul_le_mul_left (15*B+18) (show r≤total+1 by omega)
  rw [Nat.mul_comm i (15*B+18),Nat.mul_comm r (15*B+18)]
  unfold price
  rw [Nat.add_mul _ (2*(15*B+18)), Nat.add_mul _ U, Nat.add_mul _ (productsWork B),
    Nat.add_mul _ (fieldArchiveWork k B),Nat.mul_assoc 2]
  omega

theorem call (pos : 1<N) (s : BitYFlag.Slot F j f K)
    (size : proposalFee N (F.level j) K ≤ L)
    (ha : Valid ar x) (hi : RL (RIndex ar) ids t)
    (answerOK : Pays answer A (F.proposal j) (ids.flatMap (ar.fieldRecord j)) U)
    (fit : (fieldRun A ar F ids j).2.size≤B) :
    Call (closure A N x f t answer) (slot j) (encode N (fieldRun A ar F ids j))
      (price B N k K L U*((fieldRun A ar F ids j).2+1)) := by
  let P := F.proposal j
  let rs := ids.flatMap (ar.fieldRecord j)
  let g := fieldRun A ar F ids j
  obtain ⟨hp,hq,wi,wv,wr,w⟩ := bounds A ar F ids j fit
  have small {m : ℕ} (h : m≤g.2) := (Nat.size_le_size h).trans fit
  obtain ⟨r,e,rep⟩ := enter pos s size ha hi A answer fieldBody
  have p := multiply P rs rep (small hp) fieldBody afterData x f t answer j
  have q := ask_run P rs answerOK x f t r fieldBody afterData afterProduct j
  have last := finalize_paid (A:=A) P rs r (by omega) (limits pos s size) ha hi rep
    (small wi) (small wr) (small ((Nat.le_succ _).trans wv)) fit f answer fieldBody afterData afterProduct finalize j
  have h := Within.app .lam e (.app .lam p (.app .lam q last))
  exact Call.body (h.mono (charge_le (N:=N) (K:=K) (L:=L) (U:=U) hp hq wi wr w))

end BitYReconstruct.Field
#print axioms BitYReconstruct.Field.code_counted
#print axioms BitYReconstruct.Field.call
