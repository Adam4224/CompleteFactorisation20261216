module

public import AdaptiveClassDraw

@[expose] public section

/-! Astra 6.2. Every adaptive experiment with the printed quota retains
at least half its ideal fair-class probability on the same binary word. -/
noncomputable section
namespace AdaptiveClassTape
open AdaptiveClassDraw FairStoppedSuffix FairStoppedSuffix.Reader FairCursorLaw FairCursorProduct
open KalaiClassLaw KalaiOuterAcceptance ClassSamplerPrecision Filter
open scoped BigOperators Classical Topology

def execute (p : Cursor (Option α)) : {n : ℕ}→Plan α n→Cursor Bool
  | _,.stop b=>pureValue b
  | _,.flip l u=>fun w=>match w with
    | []=>(false,[])
    | false::v=>execute p l v
    | true::v=>execute p u v
  | _,.ask f=>chain p (fun z=>z.elim (pureValue false) (fun x=>execute p (f x)))

theorem connected {r : Reader (Option α)} {p : Cursor (Option α)} (agrees : fits r p)
    {n : ℕ} (tree : Plan α n) : fits (physical r tree) (execute p tree) := by
  induction tree with
  | stop b=>exact pure_fits b
  | flip l u hl hu=>
    obtain ⟨A,ha⟩:=hl
    obtain ⟨B,hb⟩:=hu
    refine ⟨max A B+1,fun w hw=>?_⟩
    cases w with
    | nil=>simp at hw
    | cons b w=>
      simp only [List.length_cons] at hw
      cases b with
      | false=>exact ha w (by omega)
      | true=>exact hb w (by omega)
  | ask f ih=>
    apply bind_fits r p agrees
    intro z
    cases z with
    | none=>exact pure_fits false
    | some x=>exact ih x

theorem original (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop, Odd N → 3≤scale N → ∀r R : ℕ, 2≤r → 1≤R → 2*R*(19+4*scale N)≤2^r →
    let K:=scale N
    let L:=PhysicalRectangleRatio.limits K r (count K r)
    ∀ tree : Plan (Reduced N) R, ∃B : ℕ, ∀m,B≤m →
      (1/2:ℝ)*AdaptiveClassDraw.ideal tree ≤
        uniform m (fun w=>score (execute (KalaiBinaryClassCursor.accepted rh grh N L) tree w).1) := by
  filter_upwards [BoundedClassDraw.original rh grh] with N hN
  intro odd large r R acc many precision
  dsimp only
  intro tree
  obtain ⟨q,conn,atoms⟩:=hN odd large r R acc many precision
  let δ:=((19:ℝ)+4*scale N)*eps r
  have cap : (R:ℝ)*δ≤1/2 := by simpa only [δ,←mul_assoc] using accuracy precision
  have nn : 0≤δ := mul_nonneg (by positivity) (range acc).1
  have one : (1:ℝ)≤R := by exact_mod_cast many
  have cost : δ≤1/2 := (le_mul_of_one_le_left nn one).trans cap
  have loss:=FairKalaiRelativeAtoms.bernoulli δ (by linarith only [cost]) R
  have keep : (1/2:ℝ)≤(1-δ)^R := by linarith only [loss,cap]
  have comp:=AdaptiveClassDraw.lower q (1-δ) (by linarith only [cost]) (sub_le_self _ nn) atoms tree
  obtain ⟨B,limit⟩:=FairCursorLaw.original (connected conn tree) score
  refine ⟨B,fun m room=>?_⟩
  rw [limit m room]
  exact (mul_le_mul_of_nonneg_right keep (nonneg tree)).trans comp

end AdaptiveClassTape
set_option linter.hashCommand false in
#print axioms AdaptiveClassTape.original
