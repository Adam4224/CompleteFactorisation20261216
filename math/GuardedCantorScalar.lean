module

public import GuardedCantorClasses
public import Mathlib.Data.Nat.Bits

@[expose] public section

/-! Astra 6.2. The binary scalar and successive prime-power stages
of the guarded genus-two trial. -/
noncomputable section
namespace GuardedCantorScalar
open Polynomial GuardedCantorArithmetic GuardedCantorStep GuardedCantorClasses
open scoped Polynomial Classical
set_option maxRecDepth 6500
set_option maxHeartbeats 2000000

variable {n p : ℕ} {S : Type*} [CommRing S] [IsDomain S] [IsDedekindDomain S]

structure Curve (f : (ZMod p)[X]) (S : Type*) [CommRing S] where
  φ : (ZMod p)[X]→+*S
  injective : Function.Injective φ
  y : S
  equation : y^2=φ f
  squarefree : Squarefree f
  odd : IsUnit (2:(ZMod p)[X])

structure GoodAt (hp : p∣n) (f : (ZMod n)[X]) (a : Pair (ZMod n)) : Prop where
  monic : a.u.Monic
  reduced : a.reduced
  valid : admissible (f.map (GenusTwoCompositeDraw.red hp)) (a.map (GenusTwoCompositeDraw.red hp))

def fieldClass [Fact p.Prime] (hp : p∣n) {f : (ZMod n)[X]}
    (model : Curve (f.map (GenusTwoCompositeDraw.red hp)) S) {a : Pair (ZMod n)}
    (h : GoodAt hp f a) : ClassGroup S :=
  classOf model.φ model.injective model.y (a.map (GenusTwoCompositeDraw.red hp)) h.valid.1.ne_zero

theorem addClassSound [NeZero n] [Fact (1<n)] [Fact p.Prime] (hp : p∣n)
    (f : (ZMod n)[X]) (model : Curve (f.map (GenusTwoCompositeDraw.red hp)) S)
    (fm : f.Monic) (fd : f.natDegree=5) {a b : Pair (ZMod n)} (ha : GoodAt hp f a)
    (hb : GoodAt hp f b) :
    sound n (fun z => ∃ h : GoodAt hp f z,
      fieldClass hp model h=fieldClass hp model ha*fieldClass hp model hb) (add f a b) := by
  have law := addSound hp f a b fm fd ha.monic hb.monic ha.reduced hb.reduced ha.valid hb.valid
  generalize eq : add f a b=r
  rw [eq] at law
  cases r with
  | ok z =>
    rcases law with ⟨m,d,v,w,comp,red⟩
    refine ⟨⟨m,d,v⟩,?_⟩
    exact (reduceClass model.φ model.injective model.y _ model.squarefree model.odd model.equation _ _
      comp.1.1 red).trans (composeClass model.φ model.injective model.y _ model.squarefree model.odd
      model.equation _ _ _ ha.valid.1.ne_zero hb.valid.1.ne_zero comp)
  | factor d => exact law
  | invalid => exact law

def identity (R : Type*) [Semiring R] : Pair R := ⟨1,0⟩

def power (f : (ZMod n)[X]) (a : Pair (ZMod n)) (k : ℕ) : Result (Pair (ZMod n)) :=
  if k=0 then .ok (identity (ZMod n))
  else (power f a k.div2).bind fun b =>
    (add f b b).bind fun d =>
    if k.bodd then add f d a else .ok d
termination_by k
decreasing_by exact Nat.binaryRec_decreasing ‹k≠0›

theorem powerSound [NeZero n] [Fact (1<n)] [Fact p.Prime] (hp : p∣n)
    (f : (ZMod n)[X]) (model : Curve (f.map (GenusTwoCompositeDraw.red hp)) S)
    (fm : f.Monic) (fd : f.natDegree=5) {a : Pair (ZMod n)} (ha : GoodAt hp f a) (k : ℕ) :
    sound n (fun z => ∃ h : GoodAt hp f z,
      fieldClass hp model h=(fieldClass hp model ha)^k) (power f a k) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rw [power]
    by_cases k0 : k=0
    · rw [if_pos k0]
      have h : GoodAt hp f (identity (ZMod n)) := by
        refine ⟨monic_one,⟨by simp [identity],by simp [identity]⟩,?_⟩
        simp only [identity,Pair.map,admissible,Polynomial.map_one,Polynomial.map_zero]
        exact ⟨monic_one,one_dvd _⟩
      refine ⟨h,?_⟩
      rw [k0,pow_zero]
      simpa only [fieldClass,identity,Pair.map,Polynomial.map_one,Polynomial.map_zero] using
        classIdentity model.φ model.injective model.y
    rw [if_neg k0]
    apply bindSound (ih k.div2 (Nat.binaryRec_decreasing k0))
    rintro b ⟨hb,eb⟩
    apply bindSound (addClassSound hp f model fm fd hb hb)
    rintro d ⟨hd,ed⟩
    have de : fieldClass hp model hd=(fieldClass hp model ha)^(2*k.div2) := by
      rw [ed,eb,two_mul,pow_add]
    have split := Nat.bodd_add_div2 k
    cases bit : k.bodd with
    | false =>
      simp only [bit,Bool.false_eq_true,if_false]
      refine ⟨hd,?_⟩
      rw [bit] at split
      exact de.trans (congrArg ((fieldClass hp model ha)^·) (by simpa using split))
    | true =>
      simp only [bit,if_true]
      have next := addClassSound hp f model fm fd hd ha
      generalize eq : add f d a=r
      rw [eq] at next
      cases r with
      | ok z =>
        obtain ⟨hz,ez⟩ := next
        refine ⟨hz,?_⟩
        rw [ez,de,←pow_succ]
        rw [bit] at split
        congr 1
        exact (Nat.add_comm _ _).trans split
      | factor d => exact next
      | invalid => exact next

def stages (f : (ZMod n)[X]) : List ℕ → Pair (ZMod n) → Result (Pair (ZMod n))
  | [], a => .ok a
  | k::ks, a => (power f a k).bind (stages f ks)

private theorem soundWeaken {A : Type*} {P Q : A → Prop} {r : Result A}
    (step : ∀ x, P x → Q x) (h : sound n P r) : sound n Q r := by
  cases r with
  | ok x => exact step x h
  | factor d => exact h
  | invalid => exact h

theorem stagesSound [NeZero n] [Fact (1<n)] [Fact p.Prime] (hp : p∣n)
    (f : (ZMod n)[X]) (model : Curve (f.map (GenusTwoCompositeDraw.red hp)) S)
    (fm : f.Monic) (fd : f.natDegree=5) (ks : List ℕ) {a : Pair (ZMod n)}
    (ha : GoodAt hp f a) :
    sound n (fun z => ∃ h : GoodAt hp f z,
      fieldClass hp model h=(fieldClass hp model ha)^ks.prod) (stages f ks a) := by
  induction ks generalizing a with
  | nil =>
    exact (show ∃ hz : GoodAt hp f a,
      fieldClass hp model hz = (fieldClass hp model ha)^1 from ⟨ha, (pow_one _).symm⟩)
  | cons k ks ih =>
    let firstPost (b : Pair (ZMod n)) : Prop :=
      ∃ hb : GoodAt hp f b, fieldClass hp model hb = (fieldClass hp model ha)^k
    let stagePost (z : Pair (ZMod n)) : Prop :=
      ∃ hz : GoodAt hp f z, fieldClass hp model hz = (fieldClass hp model ha)^(k::ks).prod
    have first : sound n firstPost (power f a k) := powerSound hp f model fm fd ha k
    have step (b : Pair (ZMod n)) (firstGood : firstPost b) : sound n stagePost (stages f ks b) := by
      obtain ⟨hb, eb⟩ := firstGood
      let tailPost (z : Pair (ZMod n)) : Prop :=
        ∃ hz : GoodAt hp f z, fieldClass hp model hz = (fieldClass hp model hb)^ks.prod
      apply soundWeaken (P := tailPost) (Q := stagePost) (r := stages f ks b) _ (ih hb)
      intro z tailGood
      obtain ⟨hz, ez⟩ := tailGood
      refine ⟨hz, ?_⟩
      calc
        fieldClass hp model hz = (fieldClass hp model hb)^ks.prod := ez
        _ = ((fieldClass hp model ha)^k)^ks.prod := congrArg (· ^ ks.prod) eb
        _ = (fieldClass hp model ha)^(k::ks).prod := (pow_mul _ _ _).symm
    change sound n stagePost ((power f a k).bind (stages f ks))
    exact bindSound (P := firstPost) (Q := stagePost) (r := power f a k) first (f := stages f ks) step

theorem finished [NeZero n] [Fact (1<n)] [Fact p.Prime] (hp : p∣n)
    (f : (ZMod n)[X]) (model : Curve (f.map (GenusTwoCompositeDraw.red hp)) S)
    (fm : f.Monic) (fd : f.natDegree=5) (ks : List ℕ) {a : Pair (ZMod n)}
    (ha : GoodAt hp f a) (no : ¬ ∃ d, stages f ks a=.factor d) :
    ∃ z, stages f ks a=.ok z ∧ ∃ h : GoodAt hp f z,
      fieldClass hp model h=(fieldClass hp model ha)^ks.prod := by
  have law := stagesSound hp f model fm fd ks ha
  generalize eq : stages f ks a=r at law
  cases r with
  | ok z => exact ⟨z,rfl,law⟩
  | factor d => exact (no ⟨d,eq⟩).elim
  | invalid => exact law.elim

#print axioms addClassSound
#print axioms powerSound
#print axioms stagesSound
#print axioms finished

end GuardedCantorScalar
