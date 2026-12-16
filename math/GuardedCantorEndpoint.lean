module

public import GuardedCantorScalar

@[expose] public section

/-! Astra 6.2. Original-block probability for the actual guarded
scalar trace following the input and affine-curve checks. -/
noncomputable section
namespace GuardedCantorEndpoint
open Polynomial GenusTwoCompositeDraw GuardedCantorArithmetic GuardedCantorStep GuardedCantorScalar
open scoped Polynomial Classical
set_option maxRecDepth 6500
set_option maxHeartbeats 2000000

structure Input (n : ℕ) where
  f : (ZMod n)[X]
  point : Pair (ZMod n)
  monic : f.Monic
  degree : f.natDegree=5

structure View {n p : ℕ} [Fact p.Prime] (hp : p∣n) (a : Input n)
    (S : Type*) [CommRing S] [IsDomain S] [IsDedekindDomain S] where
  curve : Curve (a.f.map (red hp)) S
  good : GoodAt hp a.f a.point
  identity : ∀ (z : Pair (ZMod n)) (h : GoodAt hp a.f z),
    fieldClass hp curve h=1 ↔ (z.u.map (red hp)).natDegree=0

def View.flag {n p : ℕ} [Fact p.Prime] {hp : p∣n} {a : Input n}
    {S : Type*} [CommRing S] [IsDomain S] [IsDedekindDomain S]
    (view : View hp a S) (ks : List ℕ) : Bool :=
  decide ((fieldClass hp view.curve view.good)^ks.prod=1)

structure SomeView {n p : ℕ} [Fact p.Prime] (hp : p∣n) (a : Input n) where
  carrier : Type
  ring : CommRing carrier
  dedekind : letI := ring; IsDedekindDomain carrier
  view : letI := ring; letI := dedekind; View hp a carrier

def SomeView.flag {n p : ℕ} [Fact p.Prime] {hp : p∣n} {a : Input n}
    (h : SomeView hp a) (ks : List ℕ) : Bool := by
  letI := h.ring
  letI := h.dedekind
  exact (h.view : View hp a h.carrier).flag ks

def trial {n : ℕ} (setup : Tape n→ Result (Input n)) (ks : List ℕ) (x : Tape n) :
    Result (Pair (ZMod n)) := (setup x).bind (fun a => stages a.f ks a.point)

def split {n : ℕ} (setup : Tape n→ Result (Input n)) (ks : List ℕ) (x : Tape n) : Prop :=
  ∃ d, trial setup ks x=.factor d

/-- The sole premise about the program before the scalar trace is
success of the actual guarded setup, or a proper setup divisor.
In the successful branch both flags refer to the classes of its
specializations and the same list of scalar stages. -/
theorem originalProbability {n p q : ℕ} [NeZero n] [Fact (1<n)]
    [NeZero p] [NeZero q] [Fact p.Prime] [Fact q.Prime]
    (h : p*q∣n) (cop : p.Coprime q) (G : Finset (Tape p))
    (flag : Tape p→Bool) (second : Tape q→Option Bool)
    (setup : Tape n→ Result (Input n)) (ks : List ℕ)
    (enough : ∀ b : Bool,G.card≤3*(G.filter (fun x=>flag x=b)).card)
    (entry : ∀ x : Tape n,leftTape h x∈G →
      sound n (fun a =>
        ∃ v : SomeView ((dvd_mul_right p q).trans h) a,
        ∃ w : SomeView ((dvd_mul_left q p).trans h) a,
          flag (leftTape h x)=v.flag ks ∧ second (rightTape h x)=some (w.flag ks)) (setup x)) :
    (G.card:ℝ)/(768*(p:ℝ)^8)≤
      (Nat.card {b : Bits n // inRange b ∧ split setup ks (fromBits b)}:ℝ)/((2:ℝ)^n.size)^8 := by
  refine checkedTerminalProbability h cop Fact.out Fact.out G flag second (split setup ks) enough ?_
  intro x good no
  have e := entry x good
  generalize eq : setup x=r at e
  cases r with
  | invalid => exact e.elim
  | factor d =>
    apply (no ⟨d,?_⟩).elim
    simp only [trial,eq,Result.bind]
  | ok a =>
    obtain ⟨v',w',ep,eq'⟩ := e
    let hp : p∣n := (dvd_mul_right p q).trans h
    let hq : q∣n := (dvd_mul_left q p).trans h
    letI := v'.ring
    letI := v'.dedekind
    letI := w'.ring
    letI := w'.dedekind
    let v : View hp a v'.carrier := v'.view
    let w : View hq a w'.carrier := w'.view
    have noStage : ¬ ∃ d, stages a.f ks a.point=.factor d := by
      rintro ⟨d,ed⟩
      apply no ⟨d,?_⟩
      simpa only [trial,eq,Result.bind] using ed
    obtain ⟨z,ez,hz,el⟩ := finished hp a.f v.curve a.monic a.degree ks v.good noStage
    have right := stagesSound hq a.f w.curve a.monic a.degree ks w.good
    rw [ez] at right
    obtain ⟨hw,er⟩ := right
    refine ⟨z.u,hz.monic,?_,?_⟩
    · rw [ep,SomeView.flag]
      change v.flag ks=_
      rw [View.flag,←el]
      by_cases hz0 : (z.u.map (red hp)).natDegree=0
      · simp [hz0,(v.identity z hz).mpr hz0,hp]
      · simp [hz0,mt (v.identity z hz).mp hz0,hp]
    · rw [eq',SomeView.flag]
      change some (w.flag ks)=_
      rw [View.flag,←er]
      congr 1
      by_cases hz0 : (z.u.map (red hq)).natDegree=0
      · simp [hz0,(w.identity z hw).mpr hz0,hq]
      · simp [hz0,mt (w.identity z hw).mp hz0,hq]

#print axioms originalProbability

end GuardedCantorEndpoint
