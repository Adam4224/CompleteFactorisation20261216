module

public import BoundedNativeWord
public import LiteralRootPhase
public import KalaiSamplerCost

@[expose] public section

/-! Astra 6.2. Explicit binary budget for nonresidue searches and for every returned local root index. -/
noncomputable section
namespace BoundedRootWord
open FairStoppedSuffix FairStoppedSuffix.Reader FairCursorLaw BoundedNativeWord
open KalaiLocalRootProgram KalaiLocalRootCRT KalaiRamifiedRoots KalaiTonelli KalaiTonelliSearch KalaiPhysicalFilter KalaiFactoredBits
private theorem unit_reader (p : ℕ) [Fact p.Prime] (odd : p≠2) (D : ℤ)
    (unit : ¬(p:ℤ)∣D) (k b t : ℕ) :
    ∃r : Reader _,∀w : List Bool,t*(b*Nat.clog 2 (p-1))≤w.length → r.read w=some (prepareUnit p odd D unit k b t w) := by
  by_cases he : fastPow (D:ZMod p) (p/2)=1
  · let convert := fun z : Option (ZMod p) =>
      z.bind fun x=>(baseRoot p D x).map (fun a=>signCode odd unit a k)
    refine ⟨mapped (FairTonelliSearch.reader p b t) convert,
      fun w room=>?_⟩
    rw [mapped,execute_bind,FairTonelliSearch.concrete p b t w room]
    cases hx : search p b t w with
    | mk z tail => cases z <;> simp only [prepareUnit,dif_pos he,hx,Reader.read,convert] <;> rfl
  · refine ⟨.done ((prepareUnit p odd D unit k b t []).1),fun w _=>?_⟩
    simp [prepareUnit,he,Reader.read]

theorem realizes (p : ℕ) [Fact p.Prime] (D : ℤ) (e b t : ℕ) :
    ∃r : Reader _,∀w : List Bool,t*(b*Nat.clog 2 (p-1))≤w.length → r.read w=some (prepare p D e b t w) := by
  by_cases hp : p=2
  · subst p
    exact ⟨.done (some (binaryCode D e)),fun _ _=>rfl⟩
  let v:=strip p e D
  obtain ⟨ve,eqn,u⟩:=strip_spec p e D
  by_cases full : v.1=e
  · refine ⟨.done ((prepare p D e b t []).1),fun w _=>?_⟩
    simp only [prepare,dif_neg hp,show (strip p e D).1=e from full,dif_pos,Reader.read]
  by_cases odd : v.1%2=1
  · refine ⟨.done ((prepare p D e b t []).1),fun w _=>?_⟩
    simp only [prepare,dif_neg hp,show (strip p e D).1≠e from full,dif_neg,
      show (strip p e D).1%2=1 from odd,dif_pos,Reader.read,dite_false]
  have lt : v.1<e := lt_of_le_of_ne ve full
  let j:=v.1/2
  let k:=e-v.1-1
  have dup : 2*j=v.1 := by dsimp [j];omega
  have height : k+1+2*j=e := by dsimp [k];omega
  have factor : D=(p:ℤ)^(2*j)*v.2 := by rw [dup];exact eqn
  let extend := fun c : Code v.2 (p^(k+1)) =>
    height ▸ liftCode (Fact.out : p.Prime) factor c
  obtain ⟨r,hr⟩:=unit_reader p hp v.2 (u lt) k b t
  refine ⟨mapped r (Option.map extend),fun w room=>?_⟩
  rw [mapped,execute_bind,hr w room]
  simp only [prepare,dif_neg hp,show (strip p e D).1≠e from full,dif_neg,
    show (strip p e D).1%2≠1 from odd,Reader.read]
  rfl

open FairCursorProduct

theorem pair (p : Cursor (Option α)) (f : Cursor (Option β)) {a b : ℕ}
    (l : Local p a) (r : Local f b) : Local (FairCursorProduct.run p f) (a+b) := by
  apply chain_of_reached p _ l
  intro w _
  cases (p w).1 with
  | none=>exact increase (pure none) (Nat.zero_le _)
  | some x=>exact BoundedNativeWord.map f r (Option.map (fun y=>(x,y)))

private theorem prepare_zero (p : ℕ) [Fact p.Prime] (D : ℤ) (b t : ℕ) :
    prepare p D 0 b t=pureValue ((prepare p D 0 b t []).1) := by
  funext w
  by_cases hp : p=2
  · subst p
    rfl
  · simp [prepare,hp,strip,pureValue]

theorem prime_budget (f : PrimePower) (K b t : ℕ) (D : ℤ) (room : f.p^f.e≤2^K) :
    letI : Fact f.p.Prime:=⟨f.prime⟩
    Local (prepare f.p D f.e b t) (t*(b*K)) := by
  letI : Fact f.p.Prime:=⟨f.prime⟩
  by_cases he : f.e=0
  · rw [he,prepare_zero]
    exact increase (BoundedNativeWord.pure _) (Nat.zero_le _)
  · obtain ⟨r,hr⟩:=realizes f.p D f.e b t
    have pp : f.p≤f.p^f.e := by
      obtain ⟨j,hj⟩:=Nat.exists_eq_succ_of_ne_zero he
      rw [hj,pow_succ];exact Nat.le_mul_of_pos_left _ (pow_pos f.prime.pos _)
    have wid : Nat.clog 2 (f.p-1)≤K := (Nat.clog_le_iff_le_pow (by decide : 1<2)).mpr
      ((Nat.sub_le _ _).trans (pp.trans room))
    exact increase (certified _ r _ hr) (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ wid))

theorem tables (D : ℤ) (K b t : ℕ) (fs : List PrimePower) (room : modulus (moduli fs)≤2^K) :
    Local (prepareAll D b t fs) (fs.length*(t*(b*K))) := by
  induction fs with
  | nil=>
    simp only [List.length_nil,Nat.zero_mul]
    change Local (pureValue (some ())) 0
    exact BoundedNativeWord.pure _
  | cons f fs ih=>
    letI : Fact f.p.Prime:=⟨f.prime⟩
    have budget : f.p^f.e*modulus (moduli fs)≤2^K:=room
    have left:=prime_budget f K b t D ((Nat.le_mul_of_pos_right _ (modulus_positive fs)).trans budget)
    have right:=ih ((Nat.le_mul_of_pos_left _ (pow_pos f.prime.pos _)).trans budget)
    have equal : prepareAll D b t (f::fs)=FairCursorProduct.run (prepare f.p D f.e b t) (prepareAll D b t fs) := by
      funext w
      cases step : prepare f.p D f.e b t w with
      | mk z rest=>cases z <;> simp [prepareAll,FairCursorProduct.run,FairCursorLaw.chain,FairCursorLaw.pureValue,step] <;> rfl
    rw [equal,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact pair _ _ left right

theorem indices (D : ℤ) (K b : ℕ) (ms : List ℕ) (c : Tables D ms)
    (room : modulus ms≤2^K) (pos : ∀m∈ms,0<m) :
    Local (chooseAll b ms c) (ms.length*(b*K)) := by
  induction ms with
  | nil=>
    simp only [List.length_nil,Nat.zero_mul]
    change Local (pureValue (some ())) 0
    exact BoundedNativeWord.pure _
  | cons q ms ih=>
    have posTail : ∀v∈ms,0<v:=fun v hv=>pos v (List.mem_cons_of_mem _ hv)
    have prodPos (ls : List ℕ) (hp : ∀v∈ls,0<v) : 0<modulus ls := by
      induction ls with
      | nil=>decide
      | cons v vs h=>exact Nat.mul_pos (hp _ (List.mem_cons_self (a := v) (l := vs))) (h (fun z hz=>hp z (List.mem_cons_of_mem _ hz)))
    have pp:=pos _ (List.mem_cons_self (a := q) (l := ms))
    have budget : q*modulus ms≤2^K:=room
    have qb:=(Nat.le_mul_of_pos_right q (prodPos ms posTail)).trans budget
    have tail:=ih c.2 ((Nat.le_mul_of_pos_left _ pp).trans budget) posTail
    let first:=FairRootIndices.received c.1 b
    have left : Local first (b*Nat.clog 2 c.1.size) := by
      apply certified first (FairRootIndices.one c.1 b)
      intro w hw
      rw [FairRootIndices.one,mapped,execute_bind,FairKalaiIndex.concrete _ _ _ hw];rfl
    have ix:=KalaiSamplerCost.root_index_bits (D:=D) pp qb
    rw [←c.1.size_eq_count] at ix
    have same : chooseAll b (q::ms) c=FairCursorProduct.run first (chooseAll b ms c.2) := by
      funext w
      cases hr : readIndex c.1.size b w with
      | mk z rest charge=>
        cases z with
        | none=>simp [first,FairRootIndices.received,chooseAll,FairCursorProduct.run,chain,pureValue,hr] <;> rfl
        | some j=>by_cases h : j<c.1.size <;> simp [first,FairRootIndices.received,FairRootIndices.decode,chooseAll,FairCursorProduct.run,chain,pureValue,hr,h] <;> rfl
    rw [same,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact pair _ _ (increase left (Nat.mul_le_mul_left _ ix)) tail

end BoundedRootWord
set_option linter.hashCommand false in
#print axioms BoundedRootWord.tables
set_option linter.hashCommand false in
#print axioms BoundedRootWord.indices
