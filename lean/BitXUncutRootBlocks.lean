module

public import BitXUncutBlocks
public import Batteries.Tactic.OpenPrivate
import all BoundedRootWord

@[expose] public section

/-! A nonresidue search, thinning coin and each local root index all fit
within the same single-block safety margin. -/
namespace BitXUncut.Blocks
open FairCursorLaw (Cursor chain pureValue)
open KalaiBinaryClassCursor (index)
open KalaiFactoredBits (readIndex readIndex_asCoin asCoin)
open KalaiLocalRootProgram KalaiLocalRootCRT KalaiRamifiedRoots KalaiTonelli
open KalaiTonelliSearch KalaiPhysicalFilter KalaiClassLaw
open private prepare_zero from BoundedRootWord

set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {B : ℕ}

theorem search_safe (p : ℕ) [Fact p.Prime] (b t : ℕ) (small : Nat.clog 2 (p-1)≤B) :
    Safe B (search p b t) := by
  induction t with
  | zero => exact pure _ none
  | succ t ih =>
    let next : Option ℕ → Cursor (Option (ZMod p)) := fun z => match z with
      | none => pureValue none
      | some i =>
        let x : ZMod p := (i+1 : ℕ)
        if good x then pureValue (some x) else search p b t
    have eq : search p b (t+1) = chain (index (p-1) b) next := by
      funext w
      simp only [search,chain,index]
      cases (readIndex (p-1) b w).value with
      | none => rfl
      | some i =>
        dsimp only [next]
        split <;> rfl
    rw [eq]
    apply seq (index_safe _ _ small)
    intro w
    cases (index (p-1) b w).1 with
    | none => exact pure _ _
    | some i =>
      dsimp only [next]
      split
      · exact pure _ _
      · exact ih

theorem unit_safe (p : ℕ) [Fact p.Prime] (odd : p≠2) (D : ℤ)
    (unit : ¬(p:ℤ)∣D) (k b t : ℕ) (small : Nat.clog 2 (p-1)≤B) :
    Safe B (prepareUnit p odd D unit k b t) := by
  by_cases he : fastPow (D:ZMod p) (p/2)=1
  · let convert := fun z : Option (ZMod p) =>
      z.bind fun x=>(baseRoot p D x).map (fun a=>signCode odd unit a k)
    have eq : prepareUnit p odd D unit k b t =
        fun w => (convert (search p b t w).1,(search p b t w).2) := by
      funext w
      cases hx : search p b t w with
      | mk z tail => cases z <;> simp only [prepareUnit,dite_eq_left he,hx,convert] <;> rfl
    rw [eq]
    exact map (search_safe p b t small) convert
  · have eq : prepareUnit p odd D unit k b t =
        pureValue ((prepareUnit p odd D unit k b t []).1) := by
      funext w
      simp only [prepareUnit,dite_eq_right he,pureValue]
    rw [eq]
    exact pure _ _

theorem prepare_safe (p : ℕ) [Fact p.Prime] (D : ℤ) (e b t : ℕ) (room : p^e≤2^B) :
    Safe B (prepare p D e b t) := by
  by_cases zero : e=0
  · rw [zero,prepare_zero]
    exact pure _ _
  by_cases hp : p=2
  · subst p
    exact pure _ (some (binaryCode D e))
  let v:=strip p e D
  obtain ⟨ve,eqn,u⟩:=strip_spec p e D
  by_cases full : v.1=e
  · have eq : prepare p D e b t=pureValue ((prepare p D e b t []).1) := by
      funext w
      simp only [prepare,dite_eq_right hp,show (strip p e D).1=e from full,dite_eq_left,pureValue]
    rw [eq]
    exact pure _ _
  by_cases odd : v.1%2=1
  · have eq : prepare p D e b t=pureValue ((prepare p D e b t []).1) := by
      funext w
      simp only [prepare,dite_eq_right hp,show (strip p e D).1≠e from full,
        show (strip p e D).1%2=1 from odd,dite_eq_left,pureValue,dite_false]
    rw [eq]
    exact pure _ _
  have lt : v.1<e := lt_of_le_of_ne ve full
  let j:=v.1/2
  let k:=e-v.1-1
  have dup : 2*j=v.1 := by dsimp [j];omega
  have height : k+1+2*j=e := by dsimp [k];omega
  have factor : D=(p:ℤ)^(2*j)*v.2 := by rw [dup];exact eqn
  let extend := fun c : Code v.2 (p^(k+1)) =>
    height ▸ liftCode (Fact.out : p.Prime) factor c
  have pp : p≤p^e := by
    obtain ⟨i,hi⟩:=Nat.exists_eq_succ_of_ne_zero zero
    rw [hi,pow_succ]
    exact Nat.le_mul_of_pos_left _ (pow_pos (Fact.out : p.Prime).pos _)
  have small := (Nat.clog_le_iff_le_pow (by decide : 1<2)).mpr
    ((Nat.sub_le p 1).trans (pp.trans room))
  simp only [show prepare p D e b t = fun w =>
      ((prepareUnit p hp v.2 (u lt) k b t w).1.map extend,(prepareUnit p hp v.2 (u lt) k b t w).2) from by
    funext w
    simp only [prepare,dite_eq_right hp,show (strip p e D).1≠e from full,
      show (strip p e D).1%2≠1 from odd]
    rfl]
  exact map (unit_safe p hp v.2 (u lt) k b t small) (Option.map extend)

theorem pair {α β : Type*} {p : Cursor (Option α)} {q : Cursor (Option β)}
    (l : Safe B p) (r : Safe B q) : Safe B (FairCursorProduct.run p q) := by
  unfold FairCursorProduct.run
  apply seq l
  intro w
  cases (p w).1 with
  | none => exact pure _ _
  | some x => exact map r (Option.map (fun y=>(x,y)))

theorem tables (D : ℤ) (b t : ℕ) (fs : List PrimePower) (room : modulus (moduli fs)≤2^B) :
    Safe B (prepareAll D b t fs) := by
  induction fs with
  | nil => exact pure _ (some ())
  | cons f fs ih =>
    let _ : Fact f.p.Prime:=⟨f.prime⟩
    have budget : f.p^f.e*modulus (moduli fs)≤2^B:=room
    have left:=prepare_safe f.p D f.e b t ((Nat.le_mul_of_pos_right _ (modulus_positive fs)).trans budget)
    have right:=ih ((Nat.le_mul_of_pos_left _ (pow_pos f.prime.pos _)).trans budget)
    have equal : prepareAll D b t (f::fs)=FairCursorProduct.run (prepare f.p D f.e b t) (prepareAll D b t fs) := by
      funext w
      cases step : prepare f.p D f.e b t w with
      | mk z rest=>cases z <;> simp [prepareAll,FairCursorProduct.run,chain,pureValue,step] <;> rfl
    rw [equal]
    exact pair left right

theorem indices (D : ℤ) (b : ℕ) (ms : List ℕ) (c : Tables D ms)
    (room : modulus ms≤2^B) (pos : ∀m∈ms,0<m) : Safe B (chooseAll b ms c) := by
  induction ms with
  | nil => exact pure _ (some ())
  | cons q ms ih =>
    have posTail : ∀v∈ms,0<v:=fun v hv=>pos v (List.mem_cons_of_mem _ hv)
    have prodPos (ls : List ℕ) (hp : ∀v∈ls,0<v) : 0<modulus ls := by
      induction ls with
      | nil=>decide
      | cons v vs h=>exact Nat.mul_pos (hp _ List.mem_cons_self) (h (fun z hz=>hp z (List.mem_cons_of_mem _ hz)))
    have pp:=pos _ (List.mem_cons_self (a := q) (l := ms))
    have budget : q*modulus ms≤2^B:=room
    have qb:=(Nat.le_mul_of_pos_right q (prodPos ms posTail)).trans budget
    have tail:=ih c.2 ((Nat.le_mul_of_pos_left _ pp).trans budget) posTail
    let first:=FairRootIndices.received c.1 b
    have ix:=KalaiSamplerCost.root_index_bits (D:=D) pp qb
    rw [←c.1.size_eq_count] at ix
    have left : Safe B first := map (index_safe _ b ix) (fun z=>z.bind (FairRootIndices.decode c.1))
    have same : chooseAll b (q::ms) c=FairCursorProduct.run first (chooseAll b ms c.2) := by
      funext w
      cases hr : readIndex c.1.size b w with
      | mk z rest charge=>
        cases z with
        | none=>simp [first,FairRootIndices.received,chooseAll,FairCursorProduct.run,chain,pureValue,hr]; rfl
        | some j=>by_cases h : j<c.1.size <;> simp [first,FairRootIndices.received,FairRootIndices.decode,
            chooseAll,FairCursorProduct.run,chain,pureValue,hr,h] <;> rfl
    rw [same]
    exact pair left tail

end BitXUncut.Blocks
set_option linter.hashCommand false in
#print axioms BitXUncut.Blocks.tables
set_option linter.hashCommand false in
#print axioms BitXUncut.Blocks.indices
