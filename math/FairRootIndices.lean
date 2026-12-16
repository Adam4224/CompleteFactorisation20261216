module

public import FairCursorProduct

@[expose] public section

/-! Astra 6.2. The native local index phase on a single binary input.
Each root tuple has the same mass for every prepared table of the correct size. -/
noncomputable section
namespace FairRootIndices
open FairStoppedSuffix FairStoppedSuffix.Reader FairCursorLaw FairCursorProduct
open KalaiLocalRootCRT KalaiLocalRootProgram KalaiPhysicalFilter KalaiRootCRT
open FairKalaiIndex KalaiFactoredBits

def decode {D : ℤ} {q : ℕ} (c : Code D q) (i : ℕ) : Option (ModularRoot D q) :=
  if h : i<c.size then some (c.pick ⟨i,h⟩) else none

def one {D : ℤ} {q : ℕ} (c : Code D q) (b : ℕ) :=
  mapped (choose c.size b) (fun z=>z.bind (decode c))

def received {D : ℤ} {q : ℕ} (c : Code D q) (b : ℕ) : Cursor (Option (ModularRoot D q)) :=
  fun w=>let res:=readIndex c.size b w; (res.value.bind (decode c),res.remaining)

theorem one_fits {D : ℤ} {q : ℕ} (c : Code D q) (b : ℕ) : fits (one c b) (received c b) := by
  refine ⟨b*Nat.clog 2 c.size,fun w room=>?_⟩
  rw [one,mapped,execute_bind,FairKalaiIndex.concrete _ _ _ room];rfl

theorem one_atom {D : ℤ} {q : ℕ} (c : Code D q) (b : ℕ) (x : ModularRoot D q) :
    (one c b).mean (hit x)=cappedIndexMass c.size b := by
  classical
  obtain ⟨i,eqx⟩:=c.exactPick.2 x
  have pos:=Nat.zero_le i.val |>.trans_lt i.isLt
  have eq (j : ℕ) (hj : j<c.size) : hit x (decode c j)=(if j=i.val then 1 else 0) := by
    by_cases same : j=i.val
    · subst j;simp [decode,i.isLt,eqx,hit]
    · have distinct : c.pick ⟨j,hj⟩≠x := by
        intro h;exact same (congrArg Fin.val (c.exactPick.1 (h.trans eqx.symm)))
      simp [decode,hj,hit,distinct,same]
  rw [one,map_mean,FairKalaiIndex.law _ pos b]
  simp only [Option.bind_some,Option.bind_none,show hit x none=0 from by simp [hit],mul_zero,add_zero]
  have total : (∑j ∈ Finset.range c.size,hit x (decode c j))=1 := by
    calc _ = ∑j ∈ Finset.range c.size,if j=i.val then (1:ℝ) else 0 :=
              Finset.sum_congr rfl fun j hj=>eq j (Finset.mem_range.mp hj)
         _ = _ := by simp [Finset.mem_range.mpr i.isLt]
  rw [total,mul_one]

def selections (D : ℤ) (b : ℕ) : (ms : List ℕ) → Tables D ms → Reader (Option (LocalRoots D ms))
  | [],_=>.done (some ())
  | q::ms,c=>FairCursorProduct.pair (one (q:=q) c.1 b) (selections D b ms c.2)

theorem native (D : ℤ) (b : ℕ) (ms : List ℕ) (c : Tables D ms) :
    fits (selections D b ms c) (chooseAll b ms c) := by
  induction ms with
  | nil => exact ⟨0,fun _ _=>rfl⟩
  | cons q ms ih =>
    let first:=received c.1 b
    have same : chooseAll b (q::ms) c=FairCursorProduct.run first (chooseAll b ms c.2) := by
      funext w
      cases hr : readIndex c.1.size b w with
      | mk z rest charge =>
        cases z with
        | none => simp [first,received,chooseAll,FairCursorProduct.run,chain,pureValue,hr] <;> rfl
        | some j =>
          by_cases h : j<c.1.size <;> simp [first,received,decode,chooseAll,FairCursorProduct.run,chain,pureValue,hr,h] <;> rfl
    rw [same]
    exact connected (one_fits _ b) (ih c.2)

def weight (D : ℤ) (b : ℕ) : List ℕ → ℝ
  | [] => 1
  | q::ms => cappedIndexMass (count D q) b*weight D b ms

theorem atom (D : ℤ) (b : ℕ) (ms : List ℕ) (c : Tables D ms) (x : LocalRoots D ms) :
    (selections D b ms c).mean (hit x)=weight D b ms := by
  induction ms with
  | nil => cases x;simp [selections,mean,hit,weight]
  | cons q ms ih =>
    obtain ⟨v,vs⟩:=x
    erw [selections,FairCursorProduct.point,one_atom,ih,c.1.size_eq_count,weight]

end FairRootIndices
set_option linter.hashCommand false in
#print axioms FairRootIndices.native
set_option linter.hashCommand false in
#print axioms FairRootIndices.atom
