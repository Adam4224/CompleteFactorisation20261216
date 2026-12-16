module

public import BitYGaussianVector

@[expose] public section

/-! Actual four-argument ordered Gaussian coefficient cursor. -/
namespace BitYGaussian
open BitXCode BitYCost BitYFeasible BitYPre
open BitXCode (index)
open BitYProbeCount (lambdas)
open RoughDyadicCoefficientCursor (run)
set_option maxRecDepth 22000
set_option maxHeartbeats 3900000
noncomputable section

theorem attempts : BitYSeed.Unary (fun j => j^24) := (BitYSeed.natural.power 24).fast

def body := T.app (.mk (.literal vector) (.mk (.mk (index 3) (index 2))
  (.app (BitYSeed.unary attempts) (index 2)))) (.mk (index 1) .arg)
def program := lambdas 4 body
def price (σ j d : ℕ) := vectorFee σ j d+(j.size+2)^BitYSeed.exp attempts+60

def capture (σ j d : ℕ) (w : List Bool) (ρ : T) :=
  let push := BitYProbeCount.frame
  push (.bits w) body (push (num d) (lambdas 1 body)
    (push (num j) (lambdas 2 body) (push (num σ) (lambdas 3 body) ρ)))

theorem invoke (σ j d : ℕ) (w : List Bool) (ρ : T) :
    Within body (capture σ j d w ρ) (output (run σ j d w)) (price σ j d) := by
  let r := capture σ j d w ρ
  have a := exact_cost (BitYTrie.frame_counted 3 (num σ) (ρ:=r) rfl)
  have b := exact_cost (BitYTrie.frame_counted 2 (num j) (ρ:=r) rfl)
  have c := exact_cost (BitYTrie.frame_counted 1 (num d) (ρ:=r) rfl)
  have count := BitYSeed.unary_count attempts b
  exact (Within.app (Within.mk .literal ((a.mk b).mk count)) (c.mk .arg)
    (vector_count σ j d w)).mono (by unfold price; omega)

theorem counted {σ j d : ℕ} {w : List Bool} {a b c f ρ : T} {i l m n : ℕ}
    (ha : Within a ρ (num σ) i) (hb : Within b ρ (num j) l)
    (hc : Within c ρ (num d) m) (hf : Within f ρ (.bits w) n) :
    Within (.app (.app (.app (.app program a) b) c) f) ρ (output (run σ j d w))
      (i+l+m+n+price σ j d+8) :=
  (Within.app (Within.app (Within.app (Within.app .lam ha .lam) hb .lam) hc .lam)
    hf (invoke σ j d w ρ)).mono (by omega)

theorem polynomial {S : Type} {σ j d w : S → ℕ}
    (q : Small w (fun s => (σ s).size)) (prec : Small w j) (dim : Small w d) :
    Small w (fun s => price (σ s) (j s) (d s)) := by
  let C := Small.const (w:=w)
  have tr := ((q.add prec).add (C 2)).pow (BitYSeed.exp uniform)
  have n := prec.pow 24
  have one := (n.mul ((tr.add ((C 15).mul n.bits)).add (C 90))).add (C 15)
  have all := (dim.mul ((one.add ((C 15).mul dim.bits)).add (C 105))).add (C 15)
  exact (all.add ((prec.bits.add (C 2)).pow (BitYSeed.exp attempts))).add (C 60)

end
end BitYGaussian

noncomputable def YPrograms.code.RoughDyadicCoefficientCursor.run := BitYGaussian.program

open BitXCode in
theorem YPrograms.correct.RoughDyadicCoefficientCursor.run (ρ : T) :
    Realizes (Arrow RN fun _ => Arrow RN fun _ => Arrow RN fun _ => Arrow (RL RB) fun _ =>
      RO (RP (RL (RO RI)) (RL RB))) RoughDyadicCoefficientCursor.run
        YPrograms.code.RoughDyadicCoefficientCursor.run ρ := by
  apply Realizes.lam
  rintro σ _ rfl
  apply Realizes.lam
  rintro j _ rfl
  apply Realizes.lam
  rintro d _ rfl
  apply Realizes.lam
  intro bits z rel
  rw [BitYCoin.input_repr bits z rel]
  exact ⟨_,(BitYGaussian.invoke σ j d bits ρ).value,BitYGaussian.output_ok _⟩

#print axioms YPrograms.correct.RoughDyadicCoefficientCursor.run
#print axioms BitYGaussian.counted
#print axioms BitYGaussian.polynomial
