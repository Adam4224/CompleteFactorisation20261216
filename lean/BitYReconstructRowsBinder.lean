module

public import BitYReconstructRows
public import BitYReconstructFieldRun
public import BitYFlagAccess
public import BitXCertifiedPublic

@[expose] public section

/-! Bind the fixed archive body at the source's curried interface. -/
noncomputable section
namespace BitYReconstruct.Rows
open BitXCode BitYCost BitYPre BitYReconstruct
open BitYReconstructArchive (Valid RIndex)
open NativeMixedLedger (Archive Family)
open BitPublicBackendClock (runRows)
open LiteralArchiveSquare (itinerary)
open BitYProbeCount (lambdas)
open BitXCode (index)

set_option maxRecDepth 26000
set_option maxHeartbeats 7500000

abbrev RArchive (raw k : ℕ) : Rel (Archive raw k) := fun ar =>
  more (BitYPublic.RRows raw ar.privateRows) (more (BitYFlag.RPivots k ar.pivotRows) (fun _=>True))

abbrev Rule : Rel (∀ {n raw k : ℕ}, ℕ → (ar : Archive raw k) → Family n k →
    List ar.Row → BitPublicOrderClock.Run (MainInternalChildLoop.Outcome n (ZMod n))) :=
  Arrow RN (fun {n}=> Arrow RN (fun {raw}=> Arrow RN (fun {k}=> Arrow RN (fun _=>
    Arrow (RArchive raw k) (fun ar=> Arrow (BitYFlag.RFamily n k) (fun _=>
      Arrow (RL (RIndex ar)) (fun _=>RP (BitYFlag.ROutcome n (RZ n)) RN)))))))

def main (answer M N K R F I : T) :=
  rowsCode M N K R F I (Field.code M N R F I (.literal answer))

def best (answer : T) := main answer (index 3) (index 6) (index 4) (index 2) (index 1) .arg

def applySeven (p a b c d e f g : T) :=
  ((((((p.app a).app b).app c).app d).app e).app f).app g

def reference (fallback : T) :=
  applySeven fallback (index 6) (index 5) (index 4) (index 3) (index 2) (index 1) .arg

def bigCheck : T := .app (.app leCode (natural 2)) (index 6)
def guarded (fallback answer : T) : T := .branch bigCheck (reference fallback) (best answer)
def mounted (fallback answer : T) := lambdas 7 (guarded fallback answer)

def mountEnv (body : T) (n raw k A : ℕ) (x f y ρ : T) : T :=
  push y body (push f (.lam body) (push x (.lam (.lam body)) (push (num A) (lambdas 3 body)
    (push (num k) (lambdas 4 body) (push (num raw) (lambdas 5 body) (push (num n) (lambdas 6 body) ρ))))))

def Prepared (answer : T) : Prop :=
  ∀ {n raw k : ℕ} (A : ℕ) (ar : Archive raw k) (F : Family n k) (ids : List ar.Row)
    (x f y : T), 1<n → Valid ar x → RL (RIndex ar) ids y → BitYFlag.RFamily n k F f →
    ∃ B C W U, BitYFlag.Ready F f C ∧ Fits A ar F ids B W ∧
      Itinerary.Fields A ar F ids (itinerary k) (Field.closure A n x f y answer) U B

theorem main_counted {n k raw A B C W U i j l m q p : ℕ} {M N K R F I x y f ρ : T}
    {ar : Archive raw k} {family : Family n k} {ids : List ar.Row} (answer : T)
    (big : 1<n) (archive : Valid ar x) (idRep : RL (RIndex ar) ids y) (ready : BitYFlag.Ready family f C)
    (limits : Fits A ar family ids B W)
    (fields : Itinerary.Fields A ar family ids (itinerary k) (Field.closure A n x f y answer) U B)
    (ha : Within M ρ (num A) i) (hn : Within N ρ (num n) j) (hk : Within K ρ (num k) l)
    (hr : Within R ρ x m) (hf : Within F ρ f q) (hi : Within I ρ y p) :
    Within (main answer M N K R F I) ρ (runTree (outcomeTree (residue n)) (runRows A ar family ids))
      (i+j+l+m+q+p+(i+j+m+q+p)+8+work A n k B C W U*((runRows A ar family ids).2+1)) := by
  have h := Field.code_counted ha hn hr hf hi (Within.literal (y:=answer))
  exact (rows_counted big archive idRep ready limits fields ha hn hk hr hf hi h).mono (by omega)

theorem guarded_counted {n k raw A B C W U : ℕ} {fallback answer x y f ρ : T}
    {ar : Archive raw k} {family : Family n k} {ids : List ar.Row}
    (big : 1<n) (archive : Valid ar x) (idRep : RL (RIndex ar) ids y) (ready : BitYFlag.Ready family f C)
    (limits : Fits A ar family ids B W)
    (fields : Itinerary.Fields A ar family ids (itinerary k) (Field.closure A n x f y answer) U B) :
    Within (guarded fallback answer) (mountEnv (guarded fallback answer) n raw k A x f y ρ)
      (runTree (outcomeTree (residue n)) (runRows A ar family ids))
      (work A n k B C W U*((runRows A ar family ids).2+1)+360) := by
  let e := mountEnv (guarded fallback answer) n raw k A x f y ρ
  have n' : Within (index 6) e (num n) 14 := indexed 6 rfl
  have k' : Within (index 4) e (num k) 10 := indexed 4 rfl
  have a' : Within (index 3) e (num A) 8 := indexed 3 rfl
  have x' : Within (index 2) e x 6 := indexed 2 rfl
  have f' : Within (index 1) e f 4 := indexed 1 rfl
  have y' : Within .arg e y 2 := Within.arg
  have test := le_apply (Within.literal (y:=num 2)) n'
  rw [decide_eq_true (show 2≤n by omega)] at test
  have compute := main_counted answer big archive idRep ready limits fields a' n' k' x' f' y'
  have w : min (2:ℕ).size n.size≤2 := (min_le_left _ _).trans (by decide)
  exact (Within.yes (a:=reference fallback) test compute).mono (by omega)

theorem mounted_app {n k raw A B C W U i j l m q p h : ℕ} {N D K M R F I x y f ρ fallback answer : T}
    {ar : Archive raw k} {family : Family n k} {ids : List ar.Row}
    (big : 1<n) (archive : Valid ar x) (idRep : RL (RIndex ar) ids y) (ready : BitYFlag.Ready family f C)
    (limits : Fits A ar family ids B W)
    (fields : Itinerary.Fields A ar family ids (itinerary k) (Field.closure A n x f y answer) U B)
    (hn : Within N ρ (num n) i) (hd : Within D ρ (num raw) j) (hk : Within K ρ (num k) l)
    (ha : Within M ρ (num A) m) (hr : Within R ρ x q) (hf : Within F ρ f p) (hi : Within I ρ y h) :
    Within (applySeven (mounted fallback answer) N D K M R F I) ρ
      (runTree (outcomeTree (residue n)) (runRows A ar family ids))
      (i+j+l+m+q+p+h+work A n k B C W U*((runRows A ar family ids).2+1)+380) := by
  have final := guarded_counted (fallback:=fallback) (ρ:=ρ) big archive idRep ready limits fields
  have c1 := Within.app (Within.lam (p:=lambdas 6 (guarded fallback answer))) hn Within.lam
  have c2 := Within.app c1 hd Within.lam
  have c3 := Within.app c2 hk Within.lam
  have c4 := Within.app c3 ha Within.lam
  have c5 := Within.app c4 hr Within.lam
  have c6 := Within.app c5 hf Within.lam
  exact (Within.app c6 hi final).mono (by omega)

theorem mounted_rule {fallback answer : T}
    (old : ∀ ρ,Realizes Rule (@runRows) fallback ρ) (prepared : Prepared answer) (ρ : T) :
    Realizes Rule (@runRows) (mounted fallback answer) ρ := by
  apply Realizes.lam
  rintro n nv rfl
  apply Realizes.lam
  rintro raw rv rfl
  apply Realizes.lam
  rintro k kv rfl
  apply Realizes.lam
  rintro A av rfl
  apply Realizes.lam
  intro ar x ha
  apply Realizes.lam
  intro F f hf
  apply Realizes.lam
  intro ids y hi
  let e := mountEnv (guarded fallback answer) n raw k A x f y ρ
  have n' : Within (index 6) e (num n) 14 := indexed 6 rfl
  have test := le_apply (Within.literal (y:=num 2)) n'
  by_cases h : 1<n
  · have ok : Valid ar x := ⟨ha.1,ha.2.1⟩
    obtain ⟨B,C,W,U,ready,fit,fields⟩ := prepared A ar F ids x f y h ok hi hf
    have full := guarded_counted (fallback:=fallback) (ρ:=ρ) h ok hi ready fit fields
    refine ⟨_, full.value,_,_,rfl,?_,rfl⟩
    exact outcome_repr (R:=RZ n) (fun _=>rfl) (runRows A ar F ids).1
  · have raw' : Within (index 5) e (num raw) 12 := indexed 5 rfl
    have k' : Within (index 4) e (num k) 10 := indexed 4 rfl
    have a' : Within (index 3) e (num A) 8 := indexed 3 rfl
    have x' : Within (index 2) e x 6 := indexed 2 rfl
    have f' : Within (index 1) e f 4 := indexed 1 rfl
    have y' : Within .arg e y 2 := Within.arg
    have ref := ((((((old e).app (a:=n) ⟨_,n'.value,rfl⟩).app (a:=raw) ⟨_,raw'.value,rfl⟩).app
      (a:=k) ⟨_,k'.value,rfl⟩).app (a:=A) ⟨_,a'.value,rfl⟩).app (a:=ar) ⟨_,x'.value,ha⟩).app
      (a:=F) ⟨_,f'.value,hf⟩
    obtain ⟨v,ev,rep⟩ := ref.app (a:=ids) ⟨_,y'.value,hi⟩
    rw [decide_eq_false (show ¬2≤n by omega)] at test
    exact ⟨v,.no test.value ev,rep⟩

end BitYReconstruct.Rows
end
