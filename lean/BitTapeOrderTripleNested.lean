module

public import BitTapeOrderTripleTrial

@[expose] public section

/-! The three nested counters visit exactly the reached lexicographic
prefix of the source enumeration. Each inner scan resets before return. -/
namespace BitTape.Order.Triples
open BitTape.Order.Stream (L word)
open LiteralPublicOrder BitPublicLiftClock PublicSquareSeedCounter
open Counter (counter)
open BitPublicOrderClock (Run)

def tally (d : ℕ) : L := List.replicate d .mark

def stage (l t : Word) (steps d w y b : ℕ) (aw ay ab result : L) : Store Wide Cell
  | .inl i => bank (word l) (word t) (Lift.fuel steps) (tally d) result i
  | .inr (.raw i) => counter d (triple w y b i)
  | .inr (.active i) => triple aw ay ab i
  | .inr (.candidate _) => []
  | .inr .zero => counter d 0

@[simp] theorem stage_frame_w (l t : Word) (steps d w y b i : ℕ) (aw ay ab r v f : L) :
    frame (stage l t steps d w y b aw ay ab r) .w d i v f =
      stage l t steps d i y b f ay ab v := by
  funext k
  rcases k with k|k
  · cases k <;> rfl
  · cases k with
    | raw j => cases j <;> rfl
    | active j => cases j <;> rfl
    | _ => rfl

@[simp] theorem stage_frame_y (l t : Word) (steps d w y b i : ℕ) (aw ay ab r v f : L) :
    frame (stage l t steps d w y b aw ay ab r) .y d i v f =
      stage l t steps d w i b aw f ab v := by
  funext k
  rcases k with k|k
  · cases k <;> rfl
  · cases k with
    | raw j => cases j <;> rfl
    | active j => cases j <;> rfl
    | _ => rfl

@[simp] theorem stage_frame_b (l t : Word) (steps d w y b i : ℕ) (aw ay ab r v f : L) :
    frame (stage l t steps d w y b aw ay ab r) .b d i v f =
      stage l t steps d w y i aw ay f v := by
  funext k
  rcases k with k|k
  · cases k <;> rfl
  · cases k with
    | raw j => cases j <;> rfl
    | active j => cases j <;> rfl
    | _ => rfl

@[simp] theorem stage_result (l t : Word) (steps d w y b : ℕ) (aw ay ab r v : L) :
    resultStore (stage l t steps d w y b aw ay ab r) v =
      stage l t steps d w y b aw ay ab v := by
  funext k
  rcases k with k|k
  · cases k <;> rfl
  · cases k <;> rfl

def innerTest (A d : ℕ) (test : Word→Word→Word→Run (Option Word)) (w y b : ℕ) : Run (Option Word) :=
  let actual := test (PublicSquareSeedCounter.digits d w) (PublicSquareSeedCounter.digits d y) (PublicSquareSeedCounter.digits d b)
  (actual.1,actual.2+16*(A+1)*(d+1)^2)

def middleTest (A d : ℕ) (test : Word→Word→Word→Run (Option Word)) (w y : ℕ) :=
  scanRun A (innerTest A d test w y) 0 (2^d)

def outerTest (A d : ℕ) (test : Word→Word→Word→Run (Option Word)) (w : ℕ) :=
  scanRun A (middleTest A d test w) 0 (2^d)

def inner (P : Block Seed.Port) := layer .b (one P)
def middle (P : Block Seed.Port) := layer .y (inner P)
def outer (P : Block Seed.Port) := layer .w (middle P)

def baseFee (C d : ℕ) := C+2*d+9

def innerFee (C d : ℕ) := layerPrice (baseFee C d) d
def middleFee (C d : ℕ) := layerPrice (innerFee C d) d
def outerFee (C d : ℕ) := layerPrice (middleFee C d) d

theorem inner_present {P : Block Seed.Port} {l t : Word} {steps d C : ℕ}
    {test : Word→Word→Word→Run (Option Word)} (h : Correct P l t steps d C test) (A w y : ℕ) :
    Present d (innerTest A d test w y) := by
  intro i r _ hit
  exact h.present (PublicSquareSeedCounter.digits d w) (PublicSquareSeedCounter.digits d y) (PublicSquareSeedCounter.digits d i) (PublicSquareSeedCounter.digits_length ..) (PublicSquareSeedCounter.digits_length ..)
    (PublicSquareSeedCounter.digits_length ..) r hit

theorem middle_present {P : Block Seed.Port} {l t : Word} {steps d C : ℕ}
    {test : Word→Word→Word→Run (Option Word)} (h : Correct P l t steps d C test) (A w : ℕ) :
    Present d (middleTest A d test w) := by
  intro i r _ hit
  exact scan_present (inner_present h A w i) r hit

theorem outer_present {P : Block Seed.Port} {l t : Word} {steps d C : ℕ}
    {test : Word→Word→Word→Run (Option Word)} (h : Correct P l t steps d C test) (A : ℕ) :
    Present d (outerTest A d test) := by
  intro i r _ hit
  exact scan_present (middle_present h A i) r hit

theorem inner_exec {P : Block Seed.Port} {l t : Word} {steps d C : ℕ} {test : Word→Word→Word→Run (Option Word)}
    (h : Correct P l t steps d C test) (A w y : ℕ) (aw ay : L) :
    (inner P).Exec (stage l t steps d w y 0 aw ay [] [])
      (stage l t steps d w y 0 aw ay [] (Seed.result (middleTest A d test w y).1))
      (innerFee C d*(middleTest A d test w y).2) := by
  let s := stage l t steps d w y 0 aw ay [] []
  have trial : Trial s .b d (baseFee C d) (one P) (innerTest A d test w y) := by
    intro i _
    let m := stage l t steps d w y i aw ay [.mark] []
    have g := one_exec (m:=m) h (d:=d) (w:=w) (y:=y) (b:=i) rfl rfl rfl (fun _=>rfl) rfl rfl rfl rfl
    dsimp only at g
    rw [show m=stage l t steps d w y i aw ay [.mark] [] from rfl,stage_result] at g
    have hbase := Nat.mul_le_mul_right ((test (PublicSquareSeedCounter.digits d w) (PublicSquareSeedCounter.digits d y) (PublicSquareSeedCounter.digits d i)).2)
      (show C≤baseFee C d by unfold baseFee; omega)
    have other : 21*d+18≤2*(16*(A+1)*(d+1)^2) := by ring_nf; omega
    have hmore := other.trans (Nat.mul_le_mul_right (16*(A+1)*(d+1)^2) (show 2≤baseFee C d by unfold baseFee; omega))
    simp only [s,stage_frame_b]
    have v := Nat.add_le_add hbase hmore
    exact g.mono (by simpa only [innerTest,Nat.mul_add,Nat.add_assoc] using v)
  have g := layer_exec (m:=s) (by unfold baseFee; omega) trial (inner_present h A w y) rfl A
  simpa only [s,stage_frame_b,inner,innerFee,middleTest] using g

theorem middle_exec {P : Block Seed.Port} {l t : Word} {steps d C : ℕ} {test : Word→Word→Word→Run (Option Word)}
    (h : Correct P l t steps d C test) (A w : ℕ) (aw : L) :
    (middle P).Exec (stage l t steps d w 0 0 aw [] [] [])
      (stage l t steps d w 0 0 aw [] [] (Seed.result (outerTest A d test w).1))
      (middleFee C d*(outerTest A d test w).2) := by
  let s := stage l t steps d w 0 0 aw [] [] []
  have trial : Trial s .y d (innerFee C d) (inner P) (middleTest A d test w) := by
    intro i _
    simpa only [s,stage_frame_y] using inner_exec h A w i aw [.mark]
  have g := layer_exec (m:=s) (by unfold innerFee layerPrice baseFee; omega)
    trial (middle_present h A w) rfl A
  simpa only [s,stage_frame_y,middle,middleFee,outerTest] using g

theorem outer_exec {P : Block Seed.Port} {l t : Word} {steps d C : ℕ} {test : Word→Word→Word→Run (Option Word)}
    (h : Correct P l t steps d C test) (A : ℕ) :
    (outer P).Exec (stage l t steps d 0 0 0 [] [] [] [])
      (stage l t steps d 0 0 0 [] [] [] (Seed.result (triplesRun A d test).1))
      (outerFee C d*(triplesRun A d test).2) := by
  let s := stage l t steps d 0 0 0 [] [] [] []
  have trial : Trial s .w d (middleFee C d) (middle P) (outerTest A d test) := by
    intro i _
    simpa only [s,stage_frame_w] using middle_exec h A i [.mark]
  have g := layer_exec (m:=s) (by unfold middleFee innerFee layerPrice baseFee; omega)
    trial (outer_present h A) rfl A
  have route : triplesRun A d test=scanRun A (outerTest A d test) 0 (2^d) := by
    rfl
  rw [route]
  simpa only [s,stage_frame_w,outer,outerFee] using g

end BitTape.Order.Triples
#print axioms BitTape.Order.Triples.outer_exec
