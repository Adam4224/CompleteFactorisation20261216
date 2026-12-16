module

public import RoutedPhysicalPublicRow
public import PrivatePhysicalProduct
public import Batteries.Tactic.OpenPrivate
import all FifthIncomingDebit
import all RoutedSourceSignedProduct

@[expose] public section

/-! Astra 6.2. The rational pivot demands and high field columns are
read from the whole completed private row with its actual multiplicities. -/
noncomputable section
namespace PrivatePhysicalColumns
open Filter Finset FifthWindowCase FifthIncoming FifthIncomingPublic FifthOwnRationalPopulation
open FifthIncomingNormalization (M)
open MainTopRecursiveInterface MainRoutedSchedule
open OriginalMainLocalCount (fieldForm)
open MainPrivateScreenReports (State launchable)
open MainInternalRequestLoop (Word Atom)
open MainParentChildIncidences (tapeForm)
open MainReturnedNormFactors (ValidNorm)
open FifthSourcePublicRow (publicColumn)
open PrivateWordProduct (Records)
open PrivateFactorSearchLoop (slot)
open FifthPrintedGateWiring (rationalArgument algebraicArgument accepts)
open private childRational from RoutedSourceSignedProduct
open private decoded from FifthIncomingDebit
open scoped Classical Topology BigOperators
set_option maxRecDepth 17000
set_option maxHeartbeats 3300000

def coveredRational (N : ℕ) (W : Word) :=
  ∀ a∈W,∀ pe∈a.rational,pe.1.Prime ∧ pe.1≤rationalCutoff N ∧ 0<pe.2

private theorem rationals {N n : ℕ} (A : OriginalMainLocalCount.BaseFamily N n)
    (j : Fin 5) (p Q r : ℕ) (xs : List (Option ℤ)) (bad : ℤ) (reserve : ℚ)
    (bits : RoutedPhysicalSearch.Addresses N j p Q r reserve) (W : Word)
    (ret : (RoutedPhysicalSearch.search N n A j p Q r xs bad reserve bits).2=.row W) : coveredRational N W := by
  unfold RoutedPhysicalSearch.search RoutedSourceTransaction.run RoutedSourceTransaction.search at ret
  obtain ⟨h,b,_,row⟩ := RoutedSourceSignedProduct.stepRow _ _ _ _ _ _ ret
  cases h
  let f := fieldForm A Q r
  let S := RoutedNumericalReports.code N n p Q r j f xs bad
  obtain ⟨v,words,_rank,_checks,rat,_alg,finished,shape⟩ :=
    RoutedSourceSignedProduct.reached (N:=N) (p:=p) (y:=rationalCutoff N) (Y:=childCeiling N j)
      (D:=MainRoutedRaw.domain N j p Q r) (a:=rationalArgument p Q r)
      (b:=algebraicArgument n Q r f xs) S () b W row
  let R := FifthExecutedRecognition.internal N n Q r (tapeForm Q r f xs)
  have tail := childRational j R bad v (S.algebraic () v b.2.1 b.2.2.1).factors () b.2.2.2 words finished
  intro a ha pe hp
  rw [shape] at ha
  rcases List.mem_cons.mp ha with front|back
  · subst a
    exact rat.2.1 pe hp
  · exact (tail a back).2.1 pe hp

private theorem listWitness {N : ℕ} {W : Type} (T : ℕ→Type)
    (find : (p : ℕ)→T p→MainInternalChildLoop.Outcome N W) (fs : SmallPart.Factors)
    (bits : PrivateFactorSearchLoop.Coins T fs) (out : List ((ℕ×ℕ)×W))
    (ret : PrivateFactorSearchLoop.run T find fs bits=.row out) :
    ∀ pe w,(pe,w)∈out → pe∈fs ∧ ∃ u : T pe.1,find pe.1 u=.row w := by
  induction fs generalizing out with
  | nil => cases ret; simp
  | cons a tl ih =>
    obtain ⟨u,us⟩ := bits
    cases h : find a.1 u with
    | failed => simp [PrivateFactorSearchLoop.run,h] at ret
    | factor d v => simp [PrivateFactorSearchLoop.run,h] at ret
    | row word =>
      cases e : PrivateFactorSearchLoop.run T find tl us with
      | failed => simp [PrivateFactorSearchLoop.run,h,e,PrivateFactorSearchLoop.consReturned] at ret
      | factor d v => simp [PrivateFactorSearchLoop.run,h,e,PrivateFactorSearchLoop.consReturned] at ret
      | row more =>
        simp only [PrivateFactorSearchLoop.run,h,e,PrivateFactorSearchLoop.consReturned,
          MainInternalChildLoop.Outcome.row.injEq] at ret
        subst out
        intro pe w inc
        rcases List.mem_cons.mp inc with he | tail
        · cases he
          exact ⟨List.mem_cons_self,u,h⟩
        · obtain ⟨bel,hit⟩ := ih us more e pe w tail
          exact ⟨List.mem_cons_of_mem _ bel,hit⟩

def rowColumn (ws : Records) (c : Word→ZMod 2) : ZMod 2 :=
  (ws.map (fun w=>(w.1.2:ZMod 2)*c w.2)).sum

private theorem zeroColumn (ws : Records) (c : Word→ZMod 2) (h : ∀x∈ws,c x.2=0) : rowColumn ws c=0 := by
  induction ws with
  | nil => rfl
  | cons w tl ih =>
    have rest := ih (fun x hx=>h x (List.mem_cons_of_mem _ hx))
    simpa [rowColumn,h w (List.mem_cons_self)] using rest

structure RowFacts {n : ℕ} (N Q r a : ℕ) (F : FieldIncidences.Form (n+2)) (bad : ℤ)
    (fs : SmallPart.Factors) (ws : Records) : Prop where
  factors : ws.map Prod.fst=fs
  units : PrivateWordProduct.units N Q r ws
  target : PrivateWordProduct.value N Q r ws=(a:ZMod N)
  rational : ∀w∈ws,coveredRational N w.2
  norms : ∀w∈ws,∀atom∈w.2,ValidNorm F atom
  high : ∀q : ℕ,q.Prime → 2^baseBits N<q → ¬(q:ℤ)∣bad →
    (∀s : ZMod q,rowColumn ws (fun W=>publicColumn F W q s)=0) ∧
      rowColumn ws (fun W=>(W.map (fun x=>((FieldIncidences.norm F x.point).factorization q:ZMod 2))).sum)=0

theorem returned : ∀ᶠ N : ℕ in atTop,∀(n : ℕ)[NeZero N](A : OriginalMainLocalCount.BaseFamily N n),
    (∀q : ℕ,q.Prime → q≤2^topBits N → ¬q∣N) →
    ∀Q∈fieldPrimes (M N),∀r∈offsets (M N),IsUnit (Q:ZMod N) →
    ∀xs : List (Option ℤ),xs.length=n+2 → none∉xs →
    ∀(a : ℕ) (s : State a),launchable N s → ∀ (bad : ℤ),let F:=tapeForm Q r (fieldForm A Q r) xs
    F (Fin.last (n+2))∣bad → ∀(reserve : ℚ)(bits : RoutedPrivateFactorSearch.RowTape N Q r reserve s.factors)
      (ws : Records),RoutedPrivateFactorSearch.run N n A Q r xs bad reserve s.factors bits=.row ws →
      RowFacts N Q r a F bad s.factors ws := by
  filter_upwards [PrivatePhysicalProduct.returned,RoutedPhysicalPublicRow.onTag] with N prod cols
  intro n inst A rough Q hQ r hr qu xs len full a s ready bad F lead reserve bits ws ret
  let T := RoutedPrivateFactorSearch.TagTape N Q r reserve
  let find := fun p (u : T p)=>(RoutedPhysicalSearch.search N n A (slot N p) p Q r xs bad reserve u).2
  have W := listWitness T find s.factors bits ws ret
  have valid (x) (hx : x∈ws) :
      (∀a∈x.2,ValidNorm F a) ∧ ∀q : ℕ,q.Prime → 2^baseBits N<q → ¬(q:ℤ)∣bad →
      (∀slope : ZMod q,publicColumn F x.2 q slope=0) ∧
      (x.2.map (fun a=>((FieldIncidences.norm F a.point).factorization q:ZMod 2))).sum=0 := by
    obtain ⟨member,z,found⟩ := W x.1 x.2 hx
    have mem : x.1.1∈s.primes := List.mem_toFinset.mpr (List.mem_map.mpr ⟨x.1,member,rfl⟩)
    have tag := PrivateFactorSearchLoop.slotTagged (ready.2 _ mem)
    exact cols n A (slot N x.1.1) x.1.1 Q r xs bad reserve z x.2 tag ((decoded len).mp full) found lead
  obtain ⟨fac,un,tar⟩ := prod n A rough Q hQ r hr qu xs a s ready bad reserve bits ws ret
  refine ⟨fac,un,tar,?_,fun w hw=>(valid w hw).1,?_⟩
  · intro w hw
    obtain ⟨_,z,found⟩ := W w.1 w.2 hw
    exact rationals A (slot N w.1.1) w.1.1 Q r xs bad reserve z w.2 found
  · intro q prime above good
    exact ⟨fun slope=>zeroColumn _ _ (fun w hw=>((valid w hw).2 q prime above good).1 slope),
      zeroColumn _ _ (fun w hw=>((valid w hw).2 q prime above good).2)⟩

end PrivatePhysicalColumns
